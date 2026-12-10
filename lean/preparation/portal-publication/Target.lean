import Mathlib

abbrev HardinA229571Target.Cell (n k : ℕ) := Fin n × Fin k

/-- The four kinds of bonds, each indexed once. The boundary is free. -/
inductive HardinA229571Target.Edge (n k : ℕ)
  | H (i : Fin n) (j : Fin (k - 1))
  | V (i : Fin (n - 1)) (j : Fin k)
  | D (i : Fin (n - 1)) (j : Fin (k - 1))
  | A (i : Fin (n - 1)) (j : Fin (k - 1))

def HardinA229571Target.lo {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, by omega⟩

def HardinA229571Target.hi {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, by omega⟩

def HardinA229571Target.firstCell {n k : ℕ} :
    HardinA229571Target.Edge n k → HardinA229571Target.Cell n k
  | .H i j => (i, HardinA229571Target.lo j)
  | .V i j => (HardinA229571Target.lo i, j)
  | .D i j => (HardinA229571Target.lo i, HardinA229571Target.lo j)
  | .A i j => (HardinA229571Target.lo i, HardinA229571Target.hi j)

def HardinA229571Target.secondCell {n k : ℕ} :
    HardinA229571Target.Edge n k → HardinA229571Target.Cell n k
  | .H i j => (i, HardinA229571Target.hi j)
  | .V i j => (HardinA229571Target.hi i, j)
  | .D i j => (HardinA229571Target.hi i, HardinA229571Target.hi j)
  | .A i j => (HardinA229571Target.hi i, HardinA229571Target.lo j)

def HardinA229571Target.mono {n k : ℕ} (f : HardinA229571Target.Cell n k → Fin 4)
    (e : HardinA229571Target.Edge n k) : Prop :=
  f (HardinA229571Target.firstCell e) = f (HardinA229571Target.secondCell e)

def HardinA229571Target.OneDefect {n k : ℕ} (f : HardinA229571Target.Cell n k → Fin 4) : Prop :=
  ∃! e : HardinA229571Target.Edge n k, HardinA229571Target.mono f e

/-- In the row-major word, every smaller color has already appeared. -/
def HardinA229571Target.normal {n k : ℕ} (f : HardinA229571Target.Cell n k → Fin 4) : Prop :=
  let word : Fin (n * k) → Fin 4 := fun i => f (finProdFinEquiv.symm i)
  ∀ i b, b < word i → ∃ j, j < i ∧ word j = b

noncomputable def HardinA229571Target.count (n k : ℕ) : ℕ :=
  Nat.card {f : HardinA229571Target.Cell n k → Fin 4 //
    HardinA229571Target.OneDefect f ∧ HardinA229571Target.normal f}

/-- The empirical sixth-order recurrence of OEIS A229571. -/
def wishpool_target_prop : Prop :=
  let a : ℕ → ℤ := fun m => (HardinA229571Target.count m m : ℤ)
  ∀ n : ℕ, 9 ≤ n →
    a n = 9 * a (n - 1) - 33 * a (n - 2) + 63 * a (n - 3)
      - 66 * a (n - 4) + 36 * a (n - 5) - 8 * a (n - 6)
