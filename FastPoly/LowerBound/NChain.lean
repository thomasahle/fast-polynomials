import FastPoly.Cost.MultiplicationProgram
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Basic

/-!
# Affine multiplication chains

`NChain` is the normalized arithmetic model used for the even-degree lower-bound
program. Each nonscalar multiplication has two factors that are affine in the
original inputs and in the products produced earlier. The final output is affine
in the original inputs and in all products.

The index of `NChain` is the number of nonscalar products, so a chain carries its
multiplication count intrinsically. The normalization theorem from the basic
`Circuit` syntax belongs in a separate file.
-/

namespace FastPoly.LowerBound

open FastPoly.Cost

universe u v w

/-- A finite sum of one-output circuits. The recursion follows the `Fin.succ`
ordering, so its semantic theorem is discharged by `Fin.sum_univ_succ`. -/
def sumFinCircuit {R : Type u} [Zero R] {ι : Type v} :
    (n : ℕ) → (Fin n → Circuit R ι 1) → Circuit R ι 1
  | 0, _ => .const (Zero.zero)
  | n + 1, f => .add (f 0) (sumFinCircuit n (fun i => f (Fin.succ i)))

@[simp] theorem gates_sumFinCircuit_of_zero {R : Type u} [Zero R] {ι : Type v} :
    ∀ (n : ℕ) (f : Fin n → Circuit R ι 1),
      (∀ i, (f i).gates = 0) →
      (sumFinCircuit n f).gates = GateCount.adds n := by
  intro n
  induction n with
  | zero =>
      intro f hf
      rfl
  | succ n ih =>
      intro f hf
      rw [sumFinCircuit]
      have htail : ∀ i, ((fun j => f (Fin.succ j)) i).gates = 0 := by
        intro i
        exact hf (Fin.succ i)
      have htail' := ih (fun i => f (Fin.succ i)) htail
      change (f 0).gates +
          (sumFinCircuit n (fun i => f (Fin.succ i))).gates + GateCount.adds 1 =
        GateCount.adds (n + 1)
      rw [htail', hf 0]
      apply GateCount.ext <;> simp [GateCount.add_additions,
        GateCount.add_multiplications, GateCount.adds_additions,
        GateCount.adds_multiplications]

@[simp] theorem multiplications_sumFinCircuit_of_zero {R : Type u} [Zero R]
    {ι : Type v} :
    ∀ (n : ℕ) (f : Fin n → Circuit R ι 1),
      (∀ i, (f i).gates.multiplications = 0) →
      (sumFinCircuit n f).gates.multiplications = 0 := by
  intro n
  induction n with
  | zero =>
      intro f hf
      rfl
  | succ n ih =>
      intro f hf
      simp only [sumFinCircuit, Circuit.gates, GateCount.add_multiplications,
        GateCount.adds_multiplications, hf 0, ih (fun i => f (Fin.succ i))
          (by intro i; exact hf (Fin.succ i)), Nat.zero_add, Nat.add_zero]

@[simp] theorem eval_sumFinCircuit {R : Type u} {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] {ι : Type w} :
    ∀ (n : ℕ) (f : Fin n → Circuit R ι 1) (env : ι → A),
      (sumFinCircuit n f).eval env 0 =
        algebraMap R A (Zero.zero) + ∑ i, (f i).eval env 0 := by
  intro n
  induction n with
  | zero =>
      intro f env
      change algebraMap R A (Zero.zero) =
        algebraMap R A (Zero.zero) + ∑ i : Fin 0, (f i).eval env 0
      rw [Finset.sum_eq_zero (fun i => Fin.elim0 i), add_zero]
      rfl
  | succ n ih =>
      intro f env
      rw [sumFinCircuit, Circuit.eval_add, ih]
      simp only [Fin.sum_univ_succ]
      ac_rfl

/-- An affine form in `d` external inputs and `k` previously computed products. -/
structure AffineForm (R : Type u) (d k : ℕ) where
  constant : R
  inputCoeff : Fin d → R
  gateCoeff : Fin k → R

namespace AffineForm

/-- Evaluate an affine form in an `R`-algebra. -/
noncomputable def eval {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] {d k : ℕ} (a : AffineForm R d k)
    (input : Fin d → A) (previous : Fin k → A) : A :=
  algebraMap R A a.constant
    + ∑ i, algebraMap R A (a.inputCoeff i) * input i
    + ∑ j, algebraMap R A (a.gateCoeff j) * previous j

/-- Compile an affine form to a free arithmetic circuit. -/
noncomputable def toCircuit {R : Type u} [Zero R] {d k : ℕ}
    (a : AffineForm R d k) : Circuit R (Sum (Fin d) (Fin k)) 1 :=
  .add
    (.add (.const a.constant)
      (sumFinCircuit d (fun i =>
        .scale (a.inputCoeff i) (Circuit.input (.inl i)))) )
    (sumFinCircuit k (fun j =>
      .scale (a.gateCoeff j) (Circuit.input (.inr j))))

@[simp] theorem multiplications_toCircuit {R : Type u} [Zero R] {d k : ℕ}
    (a : AffineForm R d k) :
    a.toCircuit.gates.multiplications = 0 := by
  have hd : (sumFinCircuit d (fun i : Fin d =>
      Circuit.scale (a.inputCoeff i)
        (Circuit.input (R := R) (ι := Sum (Fin d) (Fin k)) (Sum.inl i)))).gates.multiplications = 0 :=
    multiplications_sumFinCircuit_of_zero d
      (fun i : Fin d => Circuit.scale (a.inputCoeff i)
        (Circuit.input (R := R) (ι := Sum (Fin d) (Fin k)) (Sum.inl i)))
    (by intro i; rfl)
  have hk : (sumFinCircuit k (fun j : Fin k =>
      Circuit.scale (a.gateCoeff j)
        (Circuit.input (R := R) (ι := Sum (Fin d) (Fin k)) (Sum.inr j)))).gates.multiplications = 0 :=
    multiplications_sumFinCircuit_of_zero k
      (fun j : Fin k => Circuit.scale (a.gateCoeff j)
        (Circuit.input (R := R) (ι := Sum (Fin d) (Fin k)) (Sum.inr j)))
    (by intro j; rfl)
  simp only [toCircuit, Circuit.gates, GateCount.add_multiplications,
    GateCount.adds_multiplications, GateCount.zero_multiplications, hd, hk,
    Nat.zero_add, Nat.add_zero]

@[simp] theorem eval_toCircuit {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] {d k : ℕ} (a : AffineForm R d k)
    (input : Fin d → A) (previous : Fin k → A) :
    a.toCircuit.eval (Sum.elim input previous) 0 = a.eval input previous := by
  simp [toCircuit, Circuit.input, Circuit.eval, eval_sumFinCircuit, AffineForm.eval,
    Fin.sum_univ_succ, Function.comp_apply, mul_comm, add_comm, add_left_comm,
    add_assoc]

end AffineForm

/-- A normalized chain of nonscalar products.

The `snoc` constructor appends one product to a shorter chain. Its two factors
may use every earlier product, while its output may use the newly appended
product as well. -/
inductive NChain (R : Type u) (d : ℕ) : ℕ → Type u where
  | base (output : AffineForm R d 0) : NChain R d 0
  | snoc {n : ℕ} (previous : NChain R d n)
      (left right : AffineForm R d n)
      (output : AffineForm R d (n + 1)) : NChain R d (n + 1)

namespace NChain

/-- The final affine form stored by a chain. -/
def outputForm {R : Type u} {d n : ℕ} : NChain R d n → AffineForm R d n
  | .base output => output
  | .snoc _ _ _ output => output

/-- Evaluate all product gates, in topological order. -/
noncomputable def gateValues {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] {d : ℕ} :
    {n : ℕ} → NChain R d n → (Fin d → A) → Fin n → A
  | 0, .base _, _ => Fin.elim0
  | n + 1, .snoc previous left right _, input =>
      let old := gateValues previous input
      let new := AffineForm.eval left input old * AffineForm.eval right input old
      Fin.addCases old (fun _ => new)

/-- Evaluate the final affine output of a chain. -/
noncomputable def eval {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] {d n : ℕ} (chain : NChain R d n) (input : Fin d → A) : A :=
  match chain with
  | .base output => AffineForm.eval output input Fin.elim0
  | .snoc previous left right output =>
      let old := gateValues previous input
      let new := AffineForm.eval left input old * AffineForm.eval right input old
      AffineForm.eval output input (Fin.addCases old (fun _ => new))

/-- Compile all product outputs of a chain. -/
noncomputable def appendGate {R : Type u} [Zero R] {d n : ℕ}
    (previous : Circuit R (Fin d) n) (left right : AffineForm R d n) :
    Circuit R (Fin d) (n + 1) :=
  let product : Circuit R (Sum (Fin d) (Fin n)) 1 :=
    .mul (AffineForm.toCircuit left) (AffineForm.toCircuit right)
  let oldWires : Circuit R (Sum (Fin d) (Fin n)) n :=
    .wire (fun i => .inr i)
  let body : Circuit R (Sum (Fin d) (Fin n)) (n + 1) :=
    .fork oldWires product
  .bind previous body

noncomputable def gateCircuit {R : Type u} [Zero R] {d n : ℕ} :
    NChain R d n → Circuit R (Fin d) n
  | .base _ => .wire Fin.elim0
  | .snoc previous left right _ =>
      appendGate (gateCircuit previous) left right

@[simp] theorem multiplications_gateCircuit {R : Type u} [Zero R] {d n : ℕ}
    (chain : NChain R d n) :
    chain.gateCircuit.gates.multiplications = n := by
  induction chain with
  | base output => rfl
  | snoc previous left right output ih =>
      simp [gateCircuit, appendGate, Circuit.gates,
        AffineForm.multiplications_toCircuit, ih,
        GateCount.add_multiplications, Nat.zero_add, Nat.add_zero]

@[simp] theorem eval_gateCircuit {R : Type u} {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] {d n : ℕ}
    (chain : NChain R d n) (input : Fin d → A) :
    chain.gateCircuit.eval input = chain.gateValues input := by
  induction chain with
  | base output =>
      funext i
      exact Fin.elim0 i
  | snoc previous left right output ih =>
      simp [gateCircuit, appendGate, Circuit.eval, AffineForm.eval_toCircuit, ih,
        gateValues]

/-- Compile the final affine output of a chain. -/
noncomputable def outputCircuit {R : Type u} [Zero R] {d n : ℕ}
    (chain : NChain R d n) : Circuit R (Fin d) 1 :=
  .bind chain.gateCircuit (AffineForm.toCircuit chain.outputForm)

@[simp] theorem multiplications_outputCircuit {R : Type u} [Zero R] {d n : ℕ}
    (chain : NChain R d n) :
    chain.outputCircuit.gates.multiplications = n := by
  simp [outputCircuit, Circuit.gates_bind, multiplications_gateCircuit,
    AffineForm.multiplications_toCircuit]

@[simp] theorem eval_outputCircuit {R : Type u} {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] {d n : ℕ}
    (chain : NChain R d n) (input : Fin d → A) :
    chain.outputCircuit.eval input 0 = chain.eval input := by
  cases chain with
  | base output =>
      have hzero : (fun j : Fin 0 => input (j.elim0)) = Fin.elim0 := by
        funext j
        exact Fin.elim0 j
      simp [outputCircuit, outputForm, eval, gateCircuit, Circuit.input,
        AffineForm.eval_toCircuit, hzero]
  | snoc previous left right output =>
      simp [outputCircuit, outputForm, eval, gateValues, eval_gateCircuit]

/-- The number of nonscalar products is the chain index. -/
def multiplicationCount {R : Type u} {d n : ℕ} (_ : NChain R d n) : ℕ := n

@[simp] theorem multiplicationCount_eq {R : Type u} {d n : ℕ} (chain : NChain R d n) :
    multiplicationCount chain = n := rfl

/-- A chain compiles to the existing gate-counted circuit model. -/
noncomputable def toProgram {R : Type u} [CommRing R] {d n : ℕ}
    (chain : NChain R d n) :
    MultiplicationProgram R (Fin d) 1 n where
  circuit := chain.outputCircuit
  multiplication_count := by
    exact NChain.multiplications_outputCircuit chain

end NChain

namespace Circuit

universe u' v'

variable {R : Type u'} {ι : Type v'} [CommRing R]

/-! ### The raw-circuit reduction interface

The lower-bound theorem should be stated for the primitive `Circuit` syntax. A
normalization proof can then be used as a separate lemma to reduce it to `NChain`.
The semantic equality below is stated over the coefficient ring. It is enough
for the first reduction interface and avoids fixing a universe for auxiliary
algebras in the relation itself.
-/

/-- Two one-output arithmetic circuits agree on every coefficient-ring input. -/
def SemEq {ι : Type v'} (left right : Circuit R ι 1) : Prop :=
  ∀ (env : ι → R), left.eval env 0 = right.eval env 0

theorem SemEq.refl {ι : Type v'} (c : Circuit R ι 1) : SemEq c c := by
  intro env
  rfl

theorem SemEq.symm {ι : Type v'} {left right : Circuit R ι 1}
    (h : SemEq left right) : SemEq right left := by
  intro env
  exact (h env).symm

theorem SemEq.trans {ι : Type v'} {left middle right : Circuit R ι 1}
    (h₁ : SemEq left middle) (h₂ : SemEq middle right) : SemEq left right := by
  intro env
  exact (h₁ env).trans (h₂ env)

end Circuit

/-! ### Why a chain normalization theorem is sufficient

This is the logical reduction used by the eventual lower bound.  The missing
mathematical work is the `normalize` hypothesis, which should be proved by
induction on the primitive `Circuit` syntax.  Keeping this interface separate
prevents a coefficient-map theorem from silently assuming chain normal form.
-/

theorem property_of_chain_normalization
    {R : Type u} [CommRing R] {d n : ℕ}
    (P : Circuit R (Fin d) 1 → Prop)
    (hChain : ∀ chain : NChain R d n, P chain.outputCircuit)
    (hInvariant : ∀ {left right : Circuit R (Fin d) 1},
      Circuit.SemEq left right → P right → P left)
    (hNormalize : ∀ program : MultiplicationProgram R (Fin d) 1 n,
      ∃ chain : NChain R d n, Circuit.SemEq program.circuit chain.outputCircuit) :
    ∀ program : MultiplicationProgram R (Fin d) 1 n, P program.circuit := by
  intro program
  obtain ⟨chain, hEq⟩ := hNormalize program
  exact hInvariant hEq (hChain chain)

theorem nchain_normalizes_to_itself
    {R : Type u} [CommRing R] {d n : ℕ} (chain : NChain R d n) :
    ∃ chain' : NChain R d n, Circuit.SemEq chain.outputCircuit chain'.outputCircuit :=
  ⟨chain, Circuit.SemEq.refl _⟩

end FastPoly.LowerBound
