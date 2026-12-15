/-
The degree-six normal form as an explicit affine multiplication chain.

`LowerBound.Main` proves the Jacobian obstruction for the paper's six-slot
normal form.  `RawNormalization` proves that primitive arithmetic circuits can
be normalized to `NChain`s.  This file connects the two descriptions by
encoding the six slots, together with the input `x`, as seven external inputs.
-/
import FastPoly.LowerBound.Main
import FastPoly.LowerBound.RawNormalization

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace FastPoly.LowerBound

open AffineForm
open MvPolynomial

variable {F : Type*} [CommRing F]

abbrev NormalFormCircuit (F : Type*) := FastPoly.LowerBound.Circuit F

noncomputable def normalFormChain (c : NormalFormCircuit F) : NChain F 7 3 :=
  let x0 : AffineForm F 7 0 := AffineForm.input 0
  let x1 : AffineForm F 7 1 := AffineForm.input 0
  let x2 : AffineForm F 7 2 := AffineForm.input 0
  let x3 : AffineForm F 7 3 := AffineForm.input 0
  let p0 : AffineForm F 7 0 := AffineForm.input (1 : Fin 7)
  let p1 : AffineForm F 7 1 := AffineForm.input (2 : Fin 7)
  let p2 : AffineForm F 7 1 := AffineForm.input (3 : Fin 7)
  let p3 : AffineForm F 7 2 := AffineForm.input (4 : Fin 7)
  let p4 : AffineForm F 7 2 := AffineForm.input (5 : Fin 7)
  let p5 : AffineForm F 7 3 := AffineForm.input (6 : Fin 7)
  let g0 : AffineForm F 7 1 := AffineForm.gateOne
  let g0₂ : AffineForm F 7 2 := AffineForm.leftEmbed (k := 1) g0
  let g1₂ : AffineForm F 7 2 := AffineForm.rightEmbed (n := 1) g0
  let g0₃ : AffineForm F 7 3 := AffineForm.leftEmbed (k := 2) g0
  let g1₃ : AffineForm F 7 3 :=
    AffineForm.leftEmbed (k := 1) (AffineForm.rightEmbed (n := 1) g0)
  let g2₃ : AffineForm F 7 3 := AffineForm.rightEmbed (n := 2) g0
  let left1 : AffineForm F 7 0 := x0
  let right1 : AffineForm F 7 0 := AffineForm.add (AffineForm.scale c.R10 x0) p0
  let left2 : AffineForm F 7 1 :=
    AffineForm.add (AffineForm.add (AffineForm.scale c.L21 g0)
      (AffineForm.scale c.L20 x1)) p1
  let right2 : AffineForm F 7 1 :=
    AffineForm.add (AffineForm.add (AffineForm.scale c.R21 g0)
      (AffineForm.scale c.R20 x1)) p2
  let left3 : AffineForm F 7 2 :=
    AffineForm.add
      (AffineForm.add
        (AffineForm.scale c.L32 g1₂)
        (AffineForm.scale c.L31 g0₂))
      (AffineForm.add
        (AffineForm.scale c.L30 x2)
        p3)
  let right3 : AffineForm F 7 2 :=
    AffineForm.add
      (AffineForm.add
        (AffineForm.scale c.R32 g1₂)
        (AffineForm.scale c.R31 g0₂))
      (AffineForm.add
        (AffineForm.scale c.R30 x2)
        p4)
  let output : AffineForm F 7 3 :=
    AffineForm.add
      (AffineForm.add
        (AffineForm.add (AffineForm.scale c.s3 g2₃) (AffineForm.scale c.s2 g1₃))
        (AffineForm.scale c.s1 g0₃))
      (AffineForm.add (AffineForm.scale c.s0 x3) p5)
  .snoc
    (.snoc
      (.snoc (.base (AffineForm.zero (R := F) (d := 7)))
        left1 right1
        (AffineForm.zero (R := F) (d := 7)))
      left2 right2
      (AffineForm.zero (R := F) (d := 7)))
    left3 right3 output

theorem eval_normalFormChain {A : Type*} [CommRing A] [Algebra F A]
    (c : NormalFormCircuit F) (x : A) (p : Fin 6 → A) :
    (normalFormChain c).eval (Fin.cases x p) =
      out (c.map (algebraMap F A)) x p := by
  let env : Fin 7 → A := Fin.cases x p
  let cA : NormalFormCircuit A := c.map (algebraMap F A)
  have hg1 :
      (normalFormChain c).gateValues env 0 = u1 cA x p := by
    simp [normalFormChain, NChain.gateValues, env, cA, u1,
      AffineForm.eval_add, AffineForm.eval_scale, AffineForm.eval_input,
      AffineForm.eval_gateOne, AffineForm.eval_leftEmbed,
      AffineForm.eval_rightEmbed, Fin.cases, Fin.induction]
  have hg2 :
      (normalFormChain c).gateValues env 1 = u2 cA x p := by
    simp [normalFormChain, NChain.gateValues, env, cA, u1, ell2, r2, u2,
      AffineForm.eval_add, AffineForm.eval_scale, AffineForm.eval_input,
      AffineForm.eval_gateOne, AffineForm.eval_leftEmbed,
      AffineForm.eval_rightEmbed, Fin.cases, Fin.induction]
  have hg3 :
      (normalFormChain c).gateValues env 2 = u3 cA x p := by
    simp [normalFormChain, NChain.gateValues, env, cA, u1, ell2, r2, u2,
      ell3, r3, u3, AffineForm.eval_add, AffineForm.eval_scale,
      AffineForm.eval_input, AffineForm.eval_gateOne,
      AffineForm.eval_leftEmbed, AffineForm.eval_rightEmbed, Fin.cases]
  have hgate :
      (normalFormChain c).gateValues env =
        Fin.addCases (fun _ : Fin 1 => u1 cA x p)
          (Fin.addCases (fun _ : Fin 1 => u2 cA x p)
            (fun _ : Fin 1 => u3 cA x p)) := by
    funext i
    refine Fin.addCases (m := 1) (n := 2)
      (motive := fun i =>
        (normalFormChain c).gateValues env i =
          Fin.addCases (fun _ : Fin 1 => u1 cA x p)
            (Fin.addCases (fun _ : Fin 1 => u2 cA x p)
              (fun _ : Fin 1 => u3 cA x p)) i)
      (fun j => ?_) (fun j => ?_) i
    · have hj : j = 0 := Fin.eq_zero j
      subst j
      simpa only [Fin.addCases_left] using hg1
    · refine Fin.addCases (m := 1) (n := 1)
        (motive := fun j =>
          (normalFormChain c).gateValues env (Fin.natAdd 1 j) =
            Fin.addCases (fun _ : Fin 1 => u2 cA x p)
              (fun _ : Fin 1 => u3 cA x p) j)
        (fun j => ?_) (fun j => ?_) j
      · have hj : j = 0 := Fin.eq_zero j
        subst j
        simpa only [Fin.addCases_left] using hg2
      · have hj : j = 0 := Fin.eq_zero j
        subst j
        simpa only [Fin.addCases_right] using hg3
  change (normalFormChain c).outputForm.eval env
      ((normalFormChain c).gateValues env) = out cA x p
  rw [hgate]
  simp only [normalFormChain, NChain.outputForm, AffineForm.eval_add,
    AffineForm.eval_scale, AffineForm.eval_input, AffineForm.eval_gateOne,
    AffineForm.eval_leftEmbed, AffineForm.eval_rightEmbed, Fin.addCases_left,
    Fin.addCases_right, env, cA, Fin.cases, out, u1, ell2, r2, u2, ell3,
    r3, u3]
  ring

noncomputable def normalFormProgram (c : NormalFormCircuit F) :
    FastPoly.Cost.MultiplicationProgram F (Fin 7) 1 3 :=
  (normalFormChain c).toProgram

theorem normalFormProgram_eval {A : Type*} [CommRing A] [Algebra F A]
    (c : NormalFormCircuit F) (x : A) (p : Fin 6 → A) :
    (normalFormProgram c).circuit.eval (Fin.cases x p) 0 =
      out (c.map (algebraMap F A)) x p := by
  change (normalFormChain c).outputCircuit.eval (Fin.cases x p) 0 = _
  rw [NChain.eval_outputCircuit]
  exact eval_normalFormChain c x p

theorem outPoly_eq_normalFormChain_eval (c : NormalFormCircuit F) (xs : Fin 6 → F)
    (k : Fin 6) :
    outPoly c xs k =
      (normalFormChain c).eval (Fin.cases (C (xs k)) X) := by
  simpa [outPoly] using
    (eval_normalFormChain (F := F) (A := MvPolynomial (Fin 6) F) c
      (C (xs k)) X).symm

end FastPoly.LowerBound
