-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.KingDefects.HardinA229571

open D5.S3.StatisticalMechanics.Potts.KingDefects

private def hardin229571EdgeEquiv (n k : ℕ) :
    HardinA229571Target.Edge n k ≃ KingGrid.Edge n k where
  toFun
    | .H i j => .H i j
    | .V i j => .V i j
    | .D i j => .D i j
    | .A i j => .A i j
  invFun
    | .H i j => .H i j
    | .V i j => .V i j
    | .D i j => .D i j
    | .A i j => .A i j
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl

private theorem hardin229571OneDefect_iff {n k : ℕ}
    (f : HardinA229571Target.Cell n k → Fin 4) :
    HardinA229571Target.OneDefect f ↔ KingGrid.OneDefect f := by
  rw [KingGrid.oneDefect_iff]
  let E := hardin229571EdgeEquiv n k
  have mono_iff (e : HardinA229571Target.Edge n k) :
      HardinA229571Target.mono f e ↔ KingGrid.mono f (E e) := by
    cases e <;> exact Iff.rfl
  unfold HardinA229571Target.OneDefect
  constructor
  · rintro ⟨edge, hmono, hunique⟩
    refine ⟨E edge, (mono_iff edge).mp hmono, ?_⟩
    intro other hother
    have h : KingGrid.mono f (E (E.symm other)) := by
      simpa only [Equiv.apply_symm_apply] using hother
    calc
      other = E (E.symm other) := (E.apply_symm_apply other).symm
      _ = E edge := congrArg E (hunique _ ((mono_iff _).mpr h))
  · rintro ⟨edge, hmono, hunique⟩
    refine ⟨E.symm edge, (mono_iff (E.symm edge)).mpr ?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hmono
    · intro other hother
      exact E.injective ((hunique _ ((mono_iff other).mp hother)).trans
        (E.apply_symm_apply edge).symm)

private theorem hardin229571Count_eq (n k : ℕ) :
    HardinA229571Target.count n k = KingGrid.T n k := by
  classical
  have hT : KingGrid.T n k = Nat.card {f : KingGrid.Cell n k → Fin 4 //
      KingGrid.OneDefect f ∧ KingGrid.normal f} := by
    simp [KingGrid.T, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hT]
  unfold HardinA229571Target.count
  exact Nat.card_congr ((Equiv.refl (Fin n × Fin k → Fin 4)).subtypeEquiv (by
    intro f
    exact and_congr (hardin229571OneDefect_iff f) Iff.rfl))

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  change ∀ n : ℕ, 9 ≤ n →
    (HardinA229571Target.count n n : ℤ) =
      9 * (HardinA229571Target.count (n - 1) (n - 1) : ℤ)
        - 33 * (HardinA229571Target.count (n - 2) (n - 2) : ℤ)
        + 63 * (HardinA229571Target.count (n - 3) (n - 3) : ℤ)
        - 66 * (HardinA229571Target.count (n - 4) (n - 4) : ℤ)
        + 36 * (HardinA229571Target.count (n - 5) (n - 5) : ℤ)
        - 8 * (HardinA229571Target.count (n - 6) (n - 6) : ℤ)
  simpa only [hardin229571Count_eq] using HardinA229571.result
