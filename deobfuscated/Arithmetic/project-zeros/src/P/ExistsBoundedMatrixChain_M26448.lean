module

public import P.FormallyEtaleDerivationExtension_M58342

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteProbabilityActions
open MetricCone Had_100
variable {K : Type} [Field K] {G : Type} [Group G]
theorem ici_mem_hyperfilter (n : ℕ) : Set.Ici n ∈ hyperfilter ℕ :=
  mem_hyperfilter_of_finite_compl (by simp [Set.finite_Iio n])

section MeasurePreservingSubmoduleMap
variable {O : ℕ → ProbabilityAction K G} (d : ∀ n, EquivariantSubobjectMap (O n).a (O (n + 1)).a)
def iterated_finite_family_bound {n m : ℕ} (h : n ≤ m) : EquivariantSubobjectMap (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ => EquivariantSubobjectMap (O n).a (O m).a) (AdmissibleActionHom.exists_root_reflection_matrix _).siegel_value_le_of_polynomial_map
    (fun k _ D => D.trans (d k)) h
theorem iterated_map_refl_apply (n : ℕ) (x) : (iterated_finite_family_bound d (le_refl n)).adjoint_sub_eq_smul_imaginary_unit x = x := by
  simp [iterated_finite_family_bound, Nat.leRec_self]
theorem iterated_family_apply_eq {n m : ℕ} (h : n ≤ m) (x) :
    (iterated_finite_family_bound d (h.trans m.le_succ)).adjoint_sub_eq_smul_imaginary_unit x = (d m).adjoint_sub_eq_smul_imaginary_unit ((iterated_finite_family_bound d h).adjoint_sub_eq_smul_imaginary_unit x) := by
  simp only [iterated_finite_family_bound, Nat.leRec_succ _ _ h]; rfl
theorem compatible_family_iterate {n : ℕ} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) = (d m).adjoint_sub_eq_smul_imaginary_unit (x m)) {m : ℕ}
    (h : n ≤ m) : x m = (iterated_finite_family_bound d h).adjoint_sub_eq_smul_imaginary_unit (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [iterated_map_refl_apply]
  | succ m h ih => rw [iterated_family_apply_eq, hx m h, ih]
theorem iterated_map_succ_apply {n m : ℕ} (h : n + 1 ≤ m) (x) :
    (iterated_finite_family_bound d (n.le_succ.trans h)).adjoint_sub_eq_smul_imaginary_unit x = (iterated_finite_family_bound d h).adjoint_sub_eq_smul_imaginary_unit ((d n).adjoint_sub_eq_smul_imaginary_unit x) := by
  induction m, h using Nat.le_induction with
  | base => rw [iterated_family_apply_eq d le_rfl, iterated_map_refl_apply, iterated_map_refl_apply]
  | succ m h ih => rw [iterated_family_apply_eq d (n.le_succ.trans h), iterated_family_apply_eq d h, ih]

end MeasurePreservingSubmoduleMap

theorem exists_bounded_matrix_chain (O : ℕ → ProbabilityAction K G) (d : ∀ n, EquivariantSubobjectMap (O n).a (O (n + 1)).a) :
    ∃ (Ω : ProbabilityAction K G) (l : ∀ n, EquivariantSubobjectMap (O n).a Ω.a),
      (∀ n x, (l (n + 1)).adjoint_sub_eq_smul_imaginary_unit ((d n).adjoint_sub_eq_smul_imaginary_unit x) = (l n).adjoint_sub_eq_smul_imaginary_unit x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).adjoint_sub_eq_smul_imaginary_unit (x m) ∧ y (m + 1) = (d m).adjoint_sub_eq_smul_imaginary_unit (y m) ∧ matrix_family_bilinear_form (x m) (y m) = t) →
        matrix_family_bilinear_form ((l n).adjoint_sub_eq_smul_imaginary_unit (x n)) ((l n).adjoint_sub_eq_smul_imaginary_unit (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := exists_probability_action_ultraproduct (hyperfilter ℕ) O
  choose l hl using fun n => U.ultrafilter_limit_of_bounded_family (ici_mem_hyperfilter n) fun m hm => iterated_finite_family_bound d (Set.mem_Ici.1 hm)
  refine ⟨Ω, l, fun n x => ?_, fun n x y t h => ?_⟩
  · let z : ∀ m, (O m).M.F := fun m => if hm : n ≤ m then (iterated_finite_family_bound d hm).adjoint_sub_eq_smul_imaginary_unit x else 0
    rw [(hl n x z fun m hm => dite_eq_left hm).2, (hl (n + 1) _ z fun m hm => ?_).2]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (iterated_map_succ_apply d hm x)
  · obtain ⟨exists_nonarchimedean_product_approximation, hx⟩ := hl n (x n) x fun m hm => compatible_family_iterate d (fun k hk => (h k hk).1) hm
    obtain ⟨ty, hy⟩ := hl n (y n) y fun m hm => compatible_family_iterate d (fun k hk => (h k hk).2.1) hm
    rw [hx, hy]
    refine tendsto_nhds_unique (U.toSubobjectUltraproduct.tendsto_bilinear_form_1 (fun m => (O m).one) exists_nonarchimedean_product_approximation ty)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [ici_mem_hyperfilter n] with m hm using ((h m hm).2.2).symm

section Ext
variable {S : ℕ → ScaleStepHypotheses K G} (E : ∀ n, Ext (S n) (S (n + 1)))
def transition_extension {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ => Ext (S n) (S m)) (Ext.exists_root_reflection_matrix _) (fun k _ D => D.trans (E k)) h
theorem transition_refl_1 (n : ℕ) : transition_extension E (le_refl n) = Ext.exists_root_reflection_matrix _ := by
  simp [transition_extension, Nat.leRec_self]
theorem transition_succ_eq_trans {n m : ℕ} (h : n ≤ m) :
    transition_extension E (h.trans m.le_succ) = (transition_extension E h).trans (E m) := by
  simp only [transition_extension, Nat.leRec_succ _ _ h]
theorem transition_succ_1 {n m : ℕ} (h : n + 1 ≤ m) :
    transition_extension E (n.le_succ.trans h) = (E n).trans (transition_extension E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [transition_succ_eq_trans E le_rfl, transition_refl_1, transition_refl_1]; rfl
  | succ m h ih => rw [transition_succ_eq_trans E (n.le_succ.trans h), transition_succ_eq_trans E h, ih]; rfl

end Ext

theorem exists_compatible_limit_maps (S : ℕ → ScaleStepHypotheses K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : ScaleStepHypotheses K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A,
        (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := exists_probability_action_ultraproduct (hyperfilter ℕ) fun n => (S n).src
  obtain ⟨P', ⟨U'⟩⟩ := exists_probability_action_ultraproduct (hyperfilter ℕ) fun n => (S n).tgt
  obtain ⟨D, hgr, h_loc_2669⟩ :=
    U.toSubobjectUltraproduct.ultralimit_preserves_valuation (fun n => (S n).src.one) U'.toSubobjectUltraproduct fun n => (S n).d.toMeasurePreservingSubmoduleMap
  have modular_action_equivariance : ∀ g ι [Fintype ι] A,
      D.transfer_invariant_valuation_predicate ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.transfer_invariant_valuation_predicate ι A) := by
    intro g ι _ A
    obtain ⟨B, rfl⟩ := U.surj ι A
    rw [U.act, hgr, hgr, U'.act]
    exact congrArg _ (funext fun n => (S n).d.modular_action_equivariance g ι (B n))
  let T : ScaleStepHypotheses K G := ⟨P, P', { D with modular_action_equivariance }⟩
  choose J blo_104 using fun n => U.exists_admissible_action_hom (ici_mem_hyperfilter n) fun m hm => (transition_extension E hm).i
  choose J' hJ' using fun n => U'.exists_admissible_action_hom (ici_mem_hyperfilter n) fun m hm => (transition_extension E hm).i'
  refine ⟨T, fun n => ⟨J n, J' n, fun x => ?_⟩, fun n => ⟨fun ι _ A => ?_, fun ι _ A => ?_⟩⟩
  · let y : ∀ m, (S m).src.M.F := fun m => if hm : n ≤ m then (transition_extension E hm).i.adjoint_sub_eq_smul_imaginary_unit x else 0
    obtain ⟨ty, hy⟩ := (blo_104 n).2 x y fun m hm => dite_eq_left hm
    refine (congrArg D.adjoint_sub_eq_smul_imaginary_unit hy).trans ((h_loc_2669 y ty).trans ((hJ' n).2 _ _ fun m hm => ?_).2.symm)
    exact (congrArg _ (dite_eq_left hm)).trans ((transition_extension E hm).comm x)
  · rw [(blo_104 n).1 ι A _ fun m hm => dite_eq_left (c := n ≤ m) (e := fun _ => ⊤) hm,
      (blo_104 (n + 1)).1 ι _ _ fun m hm => ?_]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (by rw [transition_succ_1]; rfl)
  · rw [(hJ' n).1 ι A _ fun m hm => dite_eq_left (c := n ≤ m) (e := fun _ => ⊤) hm,
      (hJ' (n + 1)).1 ι _ _ fun m hm => ?_]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (by rw [transition_succ_1]; rfl)

end Ari_102.PrimeLocalAnalysis.FiniteProbabilityActions
