module

public import P.FormallyEtaleDerivationExtension_M58342

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteProbabilityActions
open MetricCone Had_100
variable {K : Type} [Field K] {G : Type} [Group G]

theorem ici_mem_hyperfilter (n : ℕ) : Set.Ici n ∈ hyperfilter ℕ := Nat.hyperfilter_le_atTop (mem_atTop n)

section MeasurePreservingSubmoduleMap
variable {O : ℕ → ProbabilityAction K G} (d : ∀ n, EquivariantSubobjectMap (O n).a (O (n + 1)).a)
def iterated_finite_family_bound {n m : ℕ} (h : n ≤ m) : EquivariantSubobjectMap (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ => EquivariantSubobjectMap (O n).a (O m).a) (AdmissibleActionHom.exists_root_reflection_matrix _).siegel_value_le_of_polynomial_map (fun k _ D => D.trans (d k)) h
theorem iterated_map_refl_apply (n : ℕ) (x) : (iterated_finite_family_bound d (le_refl n)).adjoint_sub_eq_smul_imaginary_unit x = x := by
  rw [iterated_finite_family_bound, Nat.leRec_self]; rfl
theorem iterated_family_apply_eq {n m : ℕ} (h : n ≤ m) (x) :
    (iterated_finite_family_bound d (h.trans m.le_succ)).adjoint_sub_eq_smul_imaginary_unit x = (d m).adjoint_sub_eq_smul_imaginary_unit ((iterated_finite_family_bound d h).adjoint_sub_eq_smul_imaginary_unit x) := by
  rw [iterated_finite_family_bound, Nat.leRec_succ (h1 := h)]; rfl
theorem compatible_family_iterate {n : ℕ} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) = (d m).adjoint_sub_eq_smul_imaginary_unit (x m)) {m : ℕ} (h : n ≤ m) :
    x m = (iterated_finite_family_bound d h).adjoint_sub_eq_smul_imaginary_unit (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [iterated_map_refl_apply]
  | succ m h ih => rw [iterated_family_apply_eq d h, ← ih, hx m h]
theorem iterated_map_succ_apply {n m : ℕ} (h : n + 1 ≤ m) (x) :
    (iterated_finite_family_bound d (n.le_succ.trans h)).adjoint_sub_eq_smul_imaginary_unit x = (iterated_finite_family_bound d h).adjoint_sub_eq_smul_imaginary_unit ((d n).adjoint_sub_eq_smul_imaginary_unit x) := by
  induction m, h using Nat.le_induction with
  | base => rw [iterated_map_refl_apply, iterated_family_apply_eq d (le_refl n), iterated_map_refl_apply]
  | succ m h ih => rw [iterated_family_apply_eq d h, ← ih, iterated_family_apply_eq d (n.le_succ.trans h)]
end MeasurePreservingSubmoduleMap

theorem exists_bounded_matrix_chain (O : ℕ → ProbabilityAction K G) (d : ∀ n, EquivariantSubobjectMap (O n).a (O (n + 1)).a) :
    ∃ (Ω : ProbabilityAction K G) (l : ∀ n, EquivariantSubobjectMap (O n).a Ω.a), (∀ n x, (l (n + 1)).adjoint_sub_eq_smul_imaginary_unit ((d n).adjoint_sub_eq_smul_imaginary_unit x) = (l n).adjoint_sub_eq_smul_imaginary_unit x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).adjoint_sub_eq_smul_imaginary_unit (x m) ∧ y (m + 1) = (d m).adjoint_sub_eq_smul_imaginary_unit (y m) ∧ matrix_family_bilinear_form (x m) (y m) = t) →
        matrix_family_bilinear_form ((l n).adjoint_sub_eq_smul_imaginary_unit (x n)) ((l n).adjoint_sub_eq_smul_imaginary_unit (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := exists_probability_action_ultraproduct (hyperfilter ℕ) O
  choose l hl using fun n => U.ultrafilter_limit_of_bounded_family (ici_mem_hyperfilter n) fun m (h : n ≤ m) => iterated_finite_family_bound d h
  refine ⟨Ω, l, fun n x => ?_, fun n x y t h => ?_⟩
  · obtain ⟨y, hy⟩ := formally_etale_derivation_extension (α := fun m => (O m).M.F) (Set.Ici n) fun m h => (iterated_finite_family_bound d h).adjoint_sub_eq_smul_imaginary_unit x
    rw [(hl n x y hy).2]
    exact (hl (n + 1) _ y fun m h => (hy m (n.le_succ.trans h)).trans (iterated_map_succ_apply d h x)).2
  · obtain ⟨exists_nonarchimedean_product_approximation, ex⟩ := hl n (x n) x fun m => compatible_family_iterate d fun k hk => (h k hk).1
    obtain ⟨ty, specialize_coefficients⟩ := hl n (y n) y fun m => compatible_family_iterate d fun k hk => (h k hk).2.1
    rw [ex, specialize_coefficients]
    refine tendsto_nhds_unique (U.toSubobjectUltraproduct.tendsto_bilinear_form_1 (fun m => (O m).one) exists_nonarchimedean_product_approximation ty) (tendsto_const_nhds.congr' ?_)
    filter_upwards [ici_mem_hyperfilter n] with m hm using (h m hm).2.2.symm

section Ext
variable {S : ℕ → ScaleStepHypotheses K G} (E : ∀ n, Ext (S n) (S (n + 1)))
def transition_extension {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ => Ext (S n) (S m)) (Ext.exists_root_reflection_matrix _) (fun k _ D => D.trans (E k)) h
theorem transition_refl_1 (n : ℕ) : transition_extension E (le_refl n) = Ext.exists_root_reflection_matrix _ := Nat.leRec_self _ _
theorem transition_succ_eq_trans {n m : ℕ} (h : n ≤ m) : transition_extension E (h.trans m.le_succ) = (transition_extension E h).trans (E m) :=
  Nat.leRec_succ _ _ h
theorem transition_succ_1 {n m : ℕ} (h : n + 1 ≤ m) : transition_extension E (n.le_succ.trans h) = (E n).trans (transition_extension E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [transition_refl_1, transition_succ_eq_trans E (le_refl n), transition_refl_1]; rfl
  | succ m h ih => rw [transition_succ_eq_trans E h, transition_succ_eq_trans E (n.le_succ.trans h), ih]; rfl
end Ext

theorem exists_compatible_limit_maps (S : ℕ → ScaleStepHypotheses K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : ScaleStepHypotheses K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := exists_probability_action_ultraproduct (hyperfilter ℕ) fun m => (S m).src
  obtain ⟨P', ⟨U'⟩⟩ := exists_probability_action_ultraproduct (hyperfilter ℕ) fun m => (S m).tgt
  obtain ⟨D, transfer_invariant_valuation_predicate, adjoint_sub_eq_smul_imaginary_unit⟩ := U.toSubobjectUltraproduct.ultralimit_preserves_valuation (fun m => (S m).src.one) U'.toSubobjectUltraproduct fun m => (S m).d.toMeasurePreservingSubmoduleMap
  have modular_action_equivariance : ∀ g ι [Fintype ι] A, D.transfer_invariant_valuation_predicate ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.transfer_invariant_valuation_predicate ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [U.act, U'.act, transfer_invariant_valuation_predicate, EquivariantSubobjectMap.modular_action_equivariance]
  choose j app lim using fun n => U.exists_admissible_action_hom (ici_mem_hyperfilter n) fun m (h : n ≤ m) => (transition_extension E h).i
  choose j' app' lim' using fun n => U'.exists_admissible_action_hom (ici_mem_hyperfilter n) fun m (h : n ≤ m) => (transition_extension E h).i'
  have comm : ∀ n x, D.adjoint_sub_eq_smul_imaginary_unit ((j n).adjoint_sub_eq_smul_imaginary_unit x) = (j' n).adjoint_sub_eq_smul_imaginary_unit ((S n).d.adjoint_sub_eq_smul_imaginary_unit x) := fun n x => by
    obtain ⟨y, hy⟩ := formally_etale_derivation_extension (α := fun m => (S m).src.M.F) (Set.Ici n) fun m h => (transition_extension E h).i.adjoint_sub_eq_smul_imaginary_unit x
    obtain ⟨eq_zero_of_mem_kernel, e⟩ := lim n x y hy
    rw [e, adjoint_sub_eq_smul_imaginary_unit y eq_zero_of_mem_kernel]
    exact (lim' n _ _ fun m h => by rw [hy m h]; exact (transition_extension E h).comm x).2.symm
  refine ⟨⟨P, P', ⟨D, modular_action_equivariance⟩⟩, fun n => ⟨j n, j' n, comm n⟩, fun n => ⟨fun ι _ A => ?_, fun ι _ A => ?_⟩⟩
  · obtain ⟨T, hT⟩ := formally_etale_derivation_extension (α := fun m => (S m).src.M.Sub ι) (Set.Ici n)
      fun m h => (transition_extension E h).i.hom.app ι A
    exact (app (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), transition_succ_1 E h]; rfl).trans
      (app n ι A T hT).symm
  · obtain ⟨T, hT⟩ := formally_etale_derivation_extension (α := fun m => (S m).tgt.M.Sub ι) (Set.Ici n)
      fun m h => (transition_extension E h).i'.hom.app ι A
    exact (app' (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), transition_succ_1 E h]; rfl).trans
      (app' n ι A T hT).symm

end Ari_102.PrimeLocalAnalysis.FiniteProbabilityActions
