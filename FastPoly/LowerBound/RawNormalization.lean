import Mathlib
import FastPoly.LowerBound.NChain
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace FastPoly.LowerBound
open FastPoly.Cost

universe u v

namespace AffineForm

noncomputable def zero {R : Type u} [OfNat R 0] {d k : ℕ} : AffineForm R d k where
  constant := 0
  inputCoeff := fun _ => 0
  gateCoeff := fun _ => 0

noncomputable def const {R : Type u} [OfNat R 0] {d k : ℕ} (r : R) : AffineForm R d k where
  constant := r
  inputCoeff := fun _ => 0
  gateCoeff := fun _ => 0

noncomputable def input {R : Type u} [Zero R] [One R] {d k : ℕ} (i : Fin d) : AffineForm R d k where
  constant := 0
  inputCoeff := fun j => if j = i then 1 else 0
  gateCoeff := fun _ => 0

noncomputable def add {R : Type u} [Add R] {d k : ℕ}
    (a b : AffineForm R d k) : AffineForm R d k where
  constant := a.constant + b.constant
  inputCoeff := fun i => a.inputCoeff i + b.inputCoeff i
  gateCoeff := fun i => a.gateCoeff i + b.gateCoeff i

noncomputable def sub {R : Type u} [Sub R] {d k : ℕ}
    (a b : AffineForm R d k) : AffineForm R d k where
  constant := a.constant - b.constant
  inputCoeff := fun i => a.inputCoeff i - b.inputCoeff i
  gateCoeff := fun i => a.gateCoeff i - b.gateCoeff i

noncomputable def neg {R : Type u} [Neg R] {d k : ℕ}
    (a : AffineForm R d k) : AffineForm R d k where
  constant := -a.constant
  inputCoeff := fun i => -a.inputCoeff i
  gateCoeff := fun i => -a.gateCoeff i

noncomputable def scale {R : Type u} [Mul R] {d k : ℕ}
    (r : R) (a : AffineForm R d k) : AffineForm R d k where
  constant := r * a.constant
  inputCoeff := fun i => r * a.inputCoeff i
  gateCoeff := fun i => r * a.gateCoeff i

@[simp] theorem eval_zero {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] {d k : ℕ} (input : Fin d → A) (previous : Fin k → A) :
    (zero : AffineForm R d k).eval input previous = 0 := by
  simp [zero, eval]

@[simp] theorem eval_const {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] {d k : ℕ} (r : R) (input : Fin d → A) (previous : Fin k → A) :
    (const r : AffineForm R d k).eval input previous = algebraMap R A r := by
  simp [const, eval]

@[simp] theorem eval_input {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] {d k : ℕ} (i : Fin d) (env : Fin d → A) (previous : Fin k → A) :
    (AffineForm.input i : AffineForm R d k).eval env previous = env i := by
  classical
  simp [AffineForm.input, eval]

@[simp] theorem eval_add {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] {d k : ℕ} (a b : AffineForm R d k) (input : Fin d → A)
    (previous : Fin k → A) :
    (add a b).eval input previous = a.eval input previous + b.eval input previous := by
  simp only [add, eval, map_add, add_mul, Finset.sum_add_distrib]
  ring

@[simp] theorem eval_sub {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] {d k : ℕ} (a b : AffineForm R d k) (input : Fin d → A)
    (previous : Fin k → A) :
    (sub a b).eval input previous = a.eval input previous - b.eval input previous := by
  simp only [sub, eval, map_sub, sub_mul, Finset.sum_sub_distrib]
  ring

@[simp] theorem eval_neg {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] {d k : ℕ} (a : AffineForm R d k) (input : Fin d → A)
    (previous : Fin k → A) :
    (neg a).eval input previous = -a.eval input previous := by
  simp only [neg, eval, map_neg, neg_mul, Finset.sum_neg_distrib]
  ring

@[simp] theorem eval_scale {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] {d k : ℕ} (r : R) (a : AffineForm R d k) (input : Fin d → A)
    (previous : Fin k → A) :
    (scale r a).eval input previous = algebraMap R A r * a.eval input previous := by
  simp only [scale, eval, map_mul, Finset.mul_sum, mul_add]
  ring

noncomputable def leftEmbed {R : Type u} [OfNat R 0] {d n k : ℕ}
    (a : AffineForm R d n) : AffineForm R d (n + k) where
  constant := a.constant
  inputCoeff := a.inputCoeff
  gateCoeff := Fin.addCases a.gateCoeff (fun _ => 0)

noncomputable def rightEmbed {R : Type u} [OfNat R 0] {d n k : ℕ}
    (a : AffineForm R d k) : AffineForm R d (n + k) where
  constant := a.constant
  inputCoeff := a.inputCoeff
  gateCoeff := Fin.addCases (fun _ => 0) a.gateCoeff

@[simp] theorem eval_leftEmbed {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] {d n k : ℕ} (a : AffineForm R d n) (input : Fin d → A)
    (old : Fin n → A) (new : Fin k → A) :
    (leftEmbed (k := k) a).eval input (Fin.addCases old new) = a.eval input old := by
  classical
  simp [leftEmbed, eval, Fin.sum_univ_add]

@[simp] theorem eval_rightEmbed {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] {d n k : ℕ} (a : AffineForm R d k) (input : Fin d → A)
    (old : Fin n → A) (new : Fin k → A) :
    (rightEmbed (n := n) a).eval input (Fin.addCases old new) = a.eval input new := by
  classical
  simp [rightEmbed, eval, Fin.sum_univ_add]

noncomputable def substitute {R : Type u} [OfNat R 0] [AddCommMonoid R] [Mul R]
    {d e n k : ℕ} (a : AffineForm R e k)
    (x : Fin e → AffineForm R d n) : AffineForm R d (n + k) where
  constant := a.constant + ∑ j, a.inputCoeff j * (x j).constant
  inputCoeff := fun i => ∑ j, a.inputCoeff j * (x j).inputCoeff i
  gateCoeff := Fin.addCases
    (fun t => ∑ j, a.inputCoeff j * (x j).gateCoeff t)
    a.gateCoeff

@[simp] theorem eval_substitute {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] {d e n k : ℕ} (a : AffineForm R e k)
    (x : Fin e → AffineForm R d n) (input : Fin d → A)
    (old : Fin n → A) (new : Fin k → A) :
    (substitute a x).eval input (Fin.addCases old new) =
      a.eval (fun j => (x j).eval input old) new := by
  classical
  simp only [substitute, eval, Fin.sum_univ_add, map_add, map_mul, map_sum,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_add,
    Fin.addCases_left, Fin.addCases_right]
  nth_rewrite 1 [Finset.sum_comm]
  nth_rewrite 2 [Finset.sum_comm]
  try simp_rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  ring

end AffineForm

end FastPoly.LowerBound

namespace FastPoly.LowerBound.NChain

open AffineForm

noncomputable def replaceOutput {R : Type u} [OfNat R 0] {d n : ℕ} :
    NChain R d n → AffineForm R d n → NChain R d n
  | .base _, a => .base a
  | .snoc previous left right _, a => .snoc previous left right a

noncomputable def append {R : Type u} [OfNat R 0] {d n k : ℕ}
    (pre : NChain R d n) : NChain R d k → NChain R d (n + k)
  | .base output => replaceOutput pre (AffineForm.rightEmbed (n := n) output)
  | .snoc previous left right output =>
      .snoc (append pre previous) (AffineForm.rightEmbed (n := n) left)
        (AffineForm.rightEmbed (n := n) right) (AffineForm.rightEmbed (n := n) output)

@[simp] theorem gateValues_replaceOutput {R : Type u} {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] {d n : ℕ}
    (chain : NChain R d n) (a : AffineForm R d n) (input : Fin d → A) :
    (replaceOutput chain a).gateValues input = chain.gateValues input := by
  induction chain with
  | base old => rfl
  | snoc previous left right old ih => rfl

@[simp] theorem addCases_assoc {α : Type u} {m n : ℕ}
    (f : Fin m → α) (g : Fin n → α) (h : Fin 1 → α) :
    @Fin.addCases (m + n) 1 (fun _ => α)
        (@Fin.addCases m n (fun _ => α) f g) h =
      @Fin.addCases m (n + 1) (fun _ => α) f
        (@Fin.addCases n 1 (fun _ => α) g h)  := by
  funext i
  refine Fin.addCases (m := m) (n := n + 1)
      (motive := fun i =>
        @Fin.addCases (m + n) 1 (fun _ => α)
            (@Fin.addCases m n (fun _ => α) f g) h i =
          @Fin.addCases m (n + 1) (fun _ => α) f
            (@Fin.addCases n 1 (fun _ => α) g h) i)
      (fun j => ?_) (fun j => ?_) i
  · have hc : Fin.castAdd (n + 1) j = Fin.castAdd 1 (Fin.castAdd n j) := by
      apply Fin.ext
      rfl
    dsimp
    rw [hc]
    simp only [Fin.addCases_left]
    rw [← hc]
    simp only [Fin.addCases_left]
  · refine Fin.addCases (m := n) (n := 1)
      (motive := fun j =>
        @Fin.addCases (m + n) 1 (fun _ => α)
            (@Fin.addCases m n (fun _ => α) f g) h (Fin.natAdd m j) =
          @Fin.addCases m (n + 1) (fun _ => α) f
            (@Fin.addCases n 1 (fun _ => α) g h) (Fin.natAdd m j))
      (fun j => ?_) (fun j => ?_) j
    · have hc : Fin.natAdd m (Fin.castAdd 1 j) =
          Fin.castAdd 1 (Fin.natAdd m j) := by
        apply Fin.ext
        rfl
      dsimp
      rw [hc]
      simp only [Fin.addCases_left, Fin.addCases_right]
      rw [← hc]
      simp only [Fin.addCases_right, Fin.addCases_left]
    · have hc : Fin.natAdd m (Fin.natAdd n j) =
          Fin.natAdd (m + n) j := by
        apply Fin.ext
        simp [Fin.natAdd]
      dsimp
      rw [hc]
      simp only [Fin.addCases_right]
      rw [← hc]
      simp only [Fin.addCases_right]


@[simp] theorem gateValues_append {R : Type u} {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] {d n k : ℕ}
    (pre : NChain R d n) (suffix : NChain R d k) (input : Fin d → A) :
    (append pre suffix).gateValues input =
      Fin.addCases (pre.gateValues input) (suffix.gateValues input) := by
  induction suffix generalizing pre with
  | base output =>
      funext i
      rw [append, gateValues_replaceOutput]
      change pre.gateValues input i =
        Fin.addCases (pre.gateValues input) (fun j : Fin 0 => Fin.elim0 j) i
      change pre.gateValues input (Fin.castAdd 0 i) =
        Fin.addCases (pre.gateValues input) (fun j : Fin 0 => Fin.elim0 j)
          (Fin.castAdd 0 i)
      simp [Fin.addCases] <;> congr 1 <;> apply Fin.ext <;> rfl
  | @snoc k previous left right output ih =>
      simpa only [append, NChain.gateValues, ih pre,
        AffineForm.eval_rightEmbed] using
        (addCases_assoc (pre.gateValues input) (previous.gateValues input)
          (fun _ : Fin 1 =>
            left.eval input (previous.gateValues input) *
              right.eval input (previous.gateValues input)))

@[simp] theorem eval_replaceOutput {R : Type u} {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] {d n : ℕ}
    (chain : NChain R d n) (a : AffineForm R d n) (input : Fin d → A) :
    (replaceOutput chain a).eval input = a.eval input (chain.gateValues input) := by
  induction chain with
  | base old => rfl
  | snoc previous left right old ih =>
      simp [replaceOutput, eval, gateValues, gateValues_replaceOutput]

@[simp] theorem eval_append {R : Type u} {A : Type v}
    [CommRing R] [CommRing A] {d n k : ℕ} [Algebra R A]
    (pre : NChain R d n) (suffix : NChain R d k) (input : Fin d → A) :
    (append pre suffix).eval input = suffix.eval input := by
  induction suffix generalizing pre with
  | base output =>
      rw [append, eval_replaceOutput]
      have hz : @Fin.addCases n 0 (fun _ => A) (pre.gateValues input)
          (fun j : Fin 0 => Fin.elim0 j) =
          pre.gateValues input := by
        funext i
        change Fin.addCases (pre.gateValues input) (fun j : Fin 0 => Fin.elim0 j)
            (Fin.castAdd 0 i) = pre.gateValues input (Fin.castAdd 0 i)
        simp [Fin.addCases] <;> congr 1 <;> apply Fin.ext <;> rfl
      rw [← hz]
      change (AffineForm.rightEmbed output).eval input
          (Fin.addCases (pre.gateValues input)
            (fun j : Fin 0 => Fin.elim0 j)) =
        output.eval input (fun j : Fin 0 => Fin.elim0 j)
      simp only [AffineForm.eval_rightEmbed]
  | @snoc k previous left right output ih =>
      simp only [append, eval, gateValues_append, AffineForm.eval_rightEmbed]
      rw [NChain.addCases_assoc]
      simpa only using (AffineForm.eval_rightEmbed output input
        (pre.gateValues input)
        (Fin.addCases (previous.gateValues input)
          (fun _ : Fin 1 =>
            left.eval input (previous.gateValues input) *
              right.eval input (previous.gateValues input))))

end FastPoly.LowerBound.NChain


namespace FastPoly.LowerBound
open FastPoly.Cost
universe u v w
namespace AffineForm

noncomputable def gateOne {R : Type u} [OfNat R 0] [One R] {d : ℕ} :
    AffineForm R d 1 where
  constant := 0
  inputCoeff := fun _ => 0
  gateCoeff := fun _ => 1

@[simp] theorem eval_gateOne {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] {d : ℕ} (input : Fin d → A) (previous : Fin 1 → A) :
    (gateOne : AffineForm R d 1).eval input previous = previous 0 := by
  simp [gateOne, eval]

noncomputable def newGate {R : Type u} [OfNat R 0] [One R] {d n : ℕ} :
    AffineForm R d (n + 1) :=
  rightEmbed (n := n) (gateOne (R := R) (d := d))

@[simp] theorem eval_newGate {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] {d n : ℕ} (input : Fin d → A) (old : Fin n → A)
    (new : Fin 1 → A) :
    (newGate (R := R) (d := d) (n := n)).eval input (Fin.addCases old new) = new 0 := by
  simp [newGate]

end AffineForm
end FastPoly.LowerBound

namespace FastPoly.LowerBound
open FastPoly.Cost
open AffineForm

structure Block {R : Type u} [CommRing R] {d m : ℕ}
    (c : Circuit R (Fin d) m) (n : ℕ) where
  chain : NChain R d n
  outputs : Fin m → AffineForm R d n
  eval_eq : ∀ (env : Fin d → R),
    c.eval env = fun i => (outputs i).eval env (chain.gateValues env)
  multiplications_eq : c.gates.multiplications = n

noncomputable def inputForms {R : Type u} [CommRing R] {d m n : ℕ}
    (outputs : Fin m → AffineForm R d n) :
    Fin (d + m) → AffineForm R d n :=
  Fin.addCases (fun i => AffineForm.input i) outputs

noncomputable def mapChain {R : Type u} [CommRing R]
    {d e n k : ℕ} (pre : NChain R d n) :
    NChain R e k → (Fin e → AffineForm R d n) → NChain R d (n + k)
  | .base output, x =>
      NChain.replaceOutput pre (AffineForm.substitute (n := n) (k := 0) output x)
  | @NChain.snoc _ _ k previous left right output, x =>
      .snoc (mapChain pre previous x)
        (AffineForm.substitute (n := n) (k := k) left x)
        (AffineForm.substitute (n := n) (k := k) right x)
        (AffineForm.substitute (n := n) (k := k + 1) output x)

@[simp] theorem gateValues_mapChain {R : Type u} [CommRing R]
    {d e n k : ℕ} (pre : NChain R d n) (body : NChain R e k)
    (x : Fin e → AffineForm R d n) (env : Fin d → R) :
    (mapChain pre body x).gateValues env =
      Fin.addCases (pre.gateValues env)
        (body.gateValues (fun j => (x j).eval env (pre.gateValues env))) := by
  induction body generalizing pre with
  | base output =>
      funext i
      rw [mapChain, NChain.gateValues_replaceOutput]
      change pre.gateValues env i =
        Fin.addCases (pre.gateValues env)
          (fun j : Fin 0 => Fin.elim0 j) i
      change pre.gateValues env (Fin.castAdd 0 i) =
        Fin.addCases (pre.gateValues env) (fun j : Fin 0 => Fin.elim0 j)
          (Fin.castAdd 0 i)
      simp [Fin.addCases] <;> congr 1 <;> apply Fin.ext <;> rfl
  | @snoc k previous left right output ih =>
      simpa only [mapChain, NChain.gateValues, ih pre,
        AffineForm.eval_substitute] using
        (NChain.addCases_assoc (pre.gateValues env)
          (previous.gateValues (fun j => (x j).eval env (pre.gateValues env)))
          (fun _ : Fin 1 =>
            left.eval (fun j => (x j).eval env (pre.gateValues env))
                (previous.gateValues (fun j => (x j).eval env (pre.gateValues env))) *
              right.eval (fun j => (x j).eval env (pre.gateValues env))
                (previous.gateValues (fun j => (x j).eval env (pre.gateValues env)))))

@[simp] theorem eval_mapChain {R : Type u} [CommRing R]
    {d e n k : ℕ} (pre : NChain R d n) (body : NChain R e k)
    (x : Fin e → AffineForm R d n) (env : Fin d → R) :
    (mapChain pre body x).eval env =
      body.eval (fun j => (x j).eval env (pre.gateValues env)) := by
  induction body generalizing pre with
  | base output =>
      rw [mapChain, NChain.eval_replaceOutput]
      have hz : @Fin.addCases n 0 (fun _ => R) (pre.gateValues env)
          (fun j : Fin 0 => Fin.elim0 j) = pre.gateValues env := by
        funext i
        change Fin.addCases (pre.gateValues env) (fun j : Fin 0 => Fin.elim0 j)
            (Fin.castAdd 0 i) = pre.gateValues env (Fin.castAdd 0 i)
        simp [Fin.addCases] <;> congr 1 <;> apply Fin.ext <;> rfl
      have hs := AffineForm.eval_substitute output x env
        (pre.gateValues env) (fun j : Fin 0 => Fin.elim0 j)
      simpa only [hz] using hs
  | @snoc k previous left right output ih =>
      simp only [mapChain, NChain.eval, gateValues_mapChain,
        AffineForm.eval_substitute]
      let env' : Fin e → R := fun j => (x j).eval env (pre.gateValues env)
      let old : Fin k → R := previous.gateValues env'
      let prod : Fin 1 → R := fun _ => left.eval env' old * right.eval env' old
      change (AffineForm.substitute output x).eval env
          (fun i => @Fin.addCases (n + k) 1 (fun _ => R)
            (@Fin.addCases n k (fun _ => R) (pre.gateValues env) old) prod i) =
        output.eval env' (@Fin.addCases k 1 (fun _ => R) old prod)
      have hgate :
          (fun i => @Fin.addCases (n + k) 1 (fun _ => R)
            (@Fin.addCases n k (fun _ => R) (pre.gateValues env) old) prod i) =
            @Fin.addCases n (k + 1) (fun _ => R) (pre.gateValues env)
              (@Fin.addCases k 1 (fun _ => R) old prod) := by
        funext i
        exact congrFun (NChain.addCases_assoc (m := n) (n := k)
          (pre.gateValues env) old prod) i
      simpa only [hgate] using
        (AffineForm.eval_substitute output x env
          (pre.gateValues env) (@Fin.addCases k 1 (fun _ => R) old prod))

noncomputable def sumEncode {d m : ℕ} : Sum (Fin d) (Fin m) → Fin (d + m)
  | Sum.inl i => Fin.castAdd m i
  | Sum.inr j => Fin.natAdd d j

@[simp] theorem sumEncode_inl {d m : ℕ} (i : Fin d) :
    sumEncode (Sum.inl i : Sum (Fin d) (Fin m)) = Fin.castAdd m i := rfl

@[simp] theorem sumEncode_inr {d m : ℕ} (j : Fin m) :
    sumEncode (Sum.inr j : Sum (Fin d) (Fin m)) = Fin.natAdd d j := rfl

@[simp] theorem compose_sumEncode {R : Type u} [CommRing R] {d m : ℕ}
    (env : Fin d → R) (values : Fin m → R) :
    (fun i => Fin.addCases env values (sumEncode i)) =
      Sum.elim env values := by
  funext i
  cases i with
  | inl j => simp [sumEncode]
  | inr j => simp [sumEncode]

@[simp] theorem eval_relabel_sumEncode {R : Type u} [CommRing R]
    {d m o : ℕ} (body : Circuit R (Sum (Fin d) (Fin m)) o)
    (env : Fin d → R) (values : Fin m → R) :
    (Circuit.relabel sumEncode body).eval (Fin.addCases env values) =
      body.eval (Sum.elim env values) := by
  rw [Circuit.eval_relabel]
  congr 1
  exact compose_sumEncode env values

def syntaxSize {R : Type u} {ι : Type v} : {m : ℕ} → Circuit R ι m → ℕ
  | _, .wire _ => 1
  | _, .const _ => 1
  | _, .add left right => syntaxSize left + syntaxSize right + 1
  | _, .sub left right => syntaxSize left + syntaxSize right + 1
  | _, .mul left right => syntaxSize left + syntaxSize right + 1
  | _, .neg p => syntaxSize p + 1
  | _, .scale _ p => syntaxSize p + 1
  | _, .fork left right => syntaxSize left + syntaxSize right + 1
  | _, .bind producer body => syntaxSize producer + syntaxSize body + 1

theorem syntaxSize_relabel {R : Type u} {ι : Type v} {m : ℕ}
    (c : Circuit R ι m) {κ : Type w} (f : ι → κ) :
    syntaxSize (Circuit.relabel f c) = syntaxSize c := by
  induction c generalizing κ with
  | wire g => rfl
  | const r => rfl
  | add left right ihl ihr =>
      change syntaxSize (Circuit.relabel f left) +
          syntaxSize (Circuit.relabel f right) + 1 =
        syntaxSize left + syntaxSize right + 1
      rw [ihl, ihr]
  | sub left right ihl ihr =>
      change syntaxSize (Circuit.relabel f left) +
          syntaxSize (Circuit.relabel f right) + 1 =
        syntaxSize left + syntaxSize right + 1
      rw [ihl, ihr]
  | mul left right ihl ihr =>
      change syntaxSize (Circuit.relabel f left) +
          syntaxSize (Circuit.relabel f right) + 1 =
        syntaxSize left + syntaxSize right + 1
      rw [ihl, ihr]
  | neg p ih =>
      change syntaxSize (Circuit.relabel f p) + 1 = syntaxSize p + 1
      rw [ih]
  | scale r p ih =>
      change syntaxSize (Circuit.relabel f p) + 1 = syntaxSize p + 1
      rw [ih]
  | fork left right ihl ihr =>
      change syntaxSize (Circuit.relabel f left) +
          syntaxSize (Circuit.relabel f right) + 1 =
        syntaxSize left + syntaxSize right + 1
      rw [ihl, ihr]
  | bind producer body ihp ihb =>
      change syntaxSize (Circuit.relabel f producer) +
          syntaxSize (Circuit.relabel (Sum.map f id) body) + 1 =
        syntaxSize producer + syntaxSize body + 1
      rw [ihp, ihb]

noncomputable def gateVariable {R : Type u} [CommRing R]
    {d n : ℕ} : AffineForm R d (n + 1) :=
  AffineForm.newGate (R := R) (d := d) (n := n)

noncomputable def normalize {R : Type u} [CommRing R] {d m : ℕ}
    (c : Circuit R (Fin d) m) : Σ n : ℕ, Block c n :=
  match c with
  | .wire f => by
      refine ⟨0, Block.mk (NChain.base (AffineForm.zero (R := R) (d := d)))
        (fun i => AffineForm.input (f i)) ?_ (by rfl)⟩
      intro env
      funext i
      simp [AffineForm.input, AffineForm.eval]
  | .const r => by
      refine ⟨0, Block.mk (NChain.base (AffineForm.zero (R := R) (d := d)))
        (fun i => AffineForm.const r) ?_ (by rfl)⟩
      intro env
      funext i
      simp [AffineForm.const, AffineForm.eval]
  | .add left right => by
      obtain ⟨n, hl⟩ := normalize left
      obtain ⟨k, hr⟩ := normalize right
      let chain : NChain R d (n + k) :=
        NChain.replaceOutput (NChain.append hl.chain hr.chain)
          (AffineForm.zero (R := R) (d := d))
      let outs : Fin 1 → AffineForm R d (n + k) := fun _ =>
        AffineForm.add (AffineForm.leftEmbed (k := k) (hl.outputs 0))
          (AffineForm.rightEmbed (n := n) (hr.outputs 0))
      refine ⟨n + k, Block.mk chain outs ?_ (by
        simp [Circuit.gates, hl.multiplications_eq, hr.multiplications_eq])⟩
      intro env
      funext i
      simp [outs, chain, Circuit.eval, NChain.gateValues_append, hl.eval_eq, hr.eval_eq,
        AffineForm.eval_add, AffineForm.eval_leftEmbed, AffineForm.eval_rightEmbed]
  | .sub left right => by
      obtain ⟨n, hl⟩ := normalize left
      obtain ⟨k, hr⟩ := normalize right
      let chain : NChain R d (n + k) :=
        NChain.replaceOutput (NChain.append hl.chain hr.chain)
          (AffineForm.zero (R := R) (d := d))
      let outs : Fin 1 → AffineForm R d (n + k) := fun _ =>
        AffineForm.sub (AffineForm.leftEmbed (k := k) (hl.outputs 0))
          (AffineForm.rightEmbed (n := n) (hr.outputs 0))
      refine ⟨n + k, Block.mk chain outs ?_ (by
        simp [Circuit.gates, hl.multiplications_eq, hr.multiplications_eq])⟩
      intro env
      funext i
      simp [outs, chain, Circuit.eval, NChain.gateValues_append, hl.eval_eq, hr.eval_eq,
        AffineForm.eval_sub, AffineForm.eval_leftEmbed, AffineForm.eval_rightEmbed]
  | .mul left right => by
      obtain ⟨n, hl⟩ := normalize left
      obtain ⟨k, hr⟩ := normalize right
      let chain : NChain R d (n + k + 1) :=
        .snoc (NChain.append hl.chain hr.chain)
          (AffineForm.leftEmbed (k := k) (hl.outputs 0))
          (AffineForm.rightEmbed (n := n) (hr.outputs 0))
          (AffineForm.zero (R := R) (d := d))
      let outs : Fin 1 → AffineForm R d (n + k + 1) :=
        fun _ => AffineForm.newGate
      refine ⟨n + k + 1, Block.mk chain outs ?_ (by
        simp [Circuit.gates, hl.multiplications_eq, hr.multiplications_eq])⟩
      intro env
      funext i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simp only [outs, chain, Circuit.eval, NChain.gateValues,
        NChain.gateValues_append, AffineForm.eval_leftEmbed,
        AffineForm.eval_rightEmbed]
      let old : Fin (n + k) → R :=
        @Fin.addCases n k (fun _ => R) (hl.chain.gateValues env)
          (hr.chain.gateValues env)
      let prod : Fin 1 → R := fun _ =>
        (hl.outputs 0).eval env (hl.chain.gateValues env) *
          (hr.outputs 0).eval env (hr.chain.gateValues env)
      change left.eval env 0 * right.eval env 0 =
        (AffineForm.newGate (R := R) (d := d) (n := n + k)).eval env
          (@Fin.addCases (n + k) 1 (fun _ => R) old prod)
      rw [AffineForm.eval_newGate]
      have hleft := congrFun (hl.eval_eq env) 0
      have hright := congrFun (hr.eval_eq env) 0
      rw [hleft, hright]
      rfl
  | .neg p => by
      obtain ⟨n, hp⟩ := normalize p
      let outs : Fin 1 → AffineForm R d n := fun _ => AffineForm.neg (hp.outputs 0)
      refine ⟨n, Block.mk hp.chain outs ?_ (by
        simpa [Circuit.gates] using hp.multiplications_eq)⟩
      intro env
      funext i
      simp [outs, Circuit.eval, hp.eval_eq, AffineForm.eval_neg]
  | .scale r p => by
      obtain ⟨n, hp⟩ := normalize p
      let outs : Fin 1 → AffineForm R d n := fun _ => AffineForm.scale r (hp.outputs 0)
      refine ⟨n, Block.mk hp.chain outs ?_ (by
        simpa [Circuit.gates] using hp.multiplications_eq)⟩
      intro env
      funext i
      simp [outs, Circuit.eval, hp.eval_eq, AffineForm.eval_scale]
  | .fork (m := ml) (o := mr) left right => by
      obtain ⟨n, hl⟩ := normalize left
      obtain ⟨k, hr⟩ := normalize right
      let chain : NChain R d (n + k) :=
        NChain.replaceOutput (NChain.append hl.chain hr.chain)
          (AffineForm.zero (R := R) (d := d))
      let outs : Fin (ml + mr) → AffineForm R d (n + k) := Fin.addCases
          (fun i => AffineForm.leftEmbed (k := k) (hl.outputs i))
          (fun j => AffineForm.rightEmbed (n := n) (hr.outputs j))
      refine ⟨n + k, Block.mk chain outs ?_ (by
        simp [Circuit.gates, hl.multiplications_eq, hr.multiplications_eq])⟩
      intro env
      funext i
      refine Fin.addCases ?_ ?_ i <;>
        simp [outs, chain, Circuit.eval, NChain.gateValues_append, hl.eval_eq, hr.eval_eq,
          AffineForm.eval_leftEmbed, AffineForm.eval_rightEmbed]
  | .bind (m := mp) producer body => by
      obtain ⟨n, hp⟩ := normalize producer
      let encoded := Circuit.relabel sumEncode body
      obtain ⟨k, hb⟩ := normalize encoded
      let x := inputForms hp.outputs
      let chain : NChain R d (n + k) := mapChain hp.chain hb.chain x
      let outs : Fin m → AffineForm R d (n + k) :=
        fun i => AffineForm.substitute (hb.outputs i) x
      refine ⟨n + k, Block.mk chain outs ?_ (by
          have hrel : (Circuit.relabel sumEncode body).gates.multiplications =
              body.gates.multiplications := by
            exact congrArg GateCount.multiplications
              (Circuit.gates_relabel body sumEncode)
          have hbody : body.gates.multiplications = k := by
            rw [← hrel]
            exact hb.multiplications_eq
          simp [Circuit.gates, hp.multiplications_eq, hbody])⟩
      intro env
      funext i
      let prefixValues := hp.chain.gateValues env
      let bodyEnv := @Fin.addCases d mp (fun _ => R) env (producer.eval env)
      have hproducer : producer.eval env =
          fun j => (hp.outputs j).eval env prefixValues := hp.eval_eq env
      have hx : (fun j : Fin (d + mp) => (x j).eval env prefixValues) =
          bodyEnv := by
        funext j
        refine Fin.addCases ?_ ?_ j <;>
          simp [x, inputForms, bodyEnv, hproducer, AffineForm.eval_input]
      have hencoded : encoded.eval bodyEnv =
          body.eval (Sum.elim env (producer.eval env)) := by
        change encoded.eval
            (@Fin.addCases d mp (fun _ => R) env (producer.eval env)) =
          body.eval (Sum.elim env (producer.eval env))
        exact eval_relabel_sumEncode body env (producer.eval env)
      change body.eval (Sum.elim env (producer.eval env)) i = _
      have hencoded_i := congrFun hencoded i
      rw [← hencoded_i]
      have hb_i := congrFun (hb.eval_eq bodyEnv) i
      rw [hb_i]
      rw [gateValues_mapChain]
      rw [AffineForm.eval_substitute, hx]
  termination_by syntaxSize c
  decreasing_by
    all_goals simp [syntaxSize, syntaxSize_relabel] <;> omega

theorem normalize_program {R : Type u} [CommRing R] {d n : ℕ}
    (program : MultiplicationProgram R (Fin d) 1 n) :
    ∃ chain : NChain R d n, Circuit.SemEq program.circuit chain.outputCircuit := by
  obtain ⟨k, block⟩ := normalize program.circuit
  have hblock := block.multiplications_eq
  have hprogram := program.multiplication_count
  have hk : k = n := hblock.symm.trans hprogram
  cases hk
  let chain : NChain R d n :=
    NChain.replaceOutput block.chain (block.outputs 0)
  refine ⟨chain, ?_⟩
  intro env
  change program.circuit.eval env 0 = chain.outputCircuit.eval env 0
  rw [NChain.eval_outputCircuit, NChain.eval_replaceOutput]
  exact congrFun (block.eval_eq env) 0

theorem property_of_chain_normalization
    {R : Type u} [CommRing R] {d n : ℕ}
    (P : Circuit R (Fin d) 1 → Prop)
    (hChain : ∀ chain : NChain R d n, P chain.outputCircuit)
    (hInvariant : ∀ {left right : Circuit R (Fin d) 1},
      Circuit.SemEq left right → P right → P left) :
    ∀ program : MultiplicationProgram R (Fin d) 1 n, P program.circuit := by
  intro program
  obtain ⟨chain, hEq⟩ := normalize_program program
  exact hInvariant hEq (hChain chain)

end FastPoly.LowerBound

namespace FastPoly.LowerBound
open FastPoly.Cost
universe u v
namespace AffineForm

/-- Preserve the first `n` gate coordinates and shift the last `k` coordinates
past a newly inserted block of `m` coordinates. -/
noncomputable def shiftSuffix {R : Type u} [OfNat R 0] {d n m k : ℕ}
    (a : AffineForm R d (n + k)) : AffineForm R d ((n + m) + k) where
  constant := a.constant
  inputCoeff := a.inputCoeff
  gateCoeff := Fin.addCases
    (Fin.addCases (fun i => a.gateCoeff (Fin.castAdd k i)) (fun _ => 0))
    (fun j => a.gateCoeff (Fin.natAdd n j))

@[simp] theorem eval_shiftSuffix {R : Type u} {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] {d n m k : ℕ}
    (a : AffineForm R d (n + k)) (input : Fin d → A)
    (pre : Fin n → A) (middle : Fin m → A) (suffix : Fin k → A) :
    (shiftSuffix (m := m) a).eval input
        (Fin.addCases (Fin.addCases pre middle) suffix) =
      a.eval input (Fin.addCases pre suffix) := by
  classical
  simp [shiftSuffix, eval, Fin.sum_univ_add]

end AffineForm
end FastPoly.LowerBound

