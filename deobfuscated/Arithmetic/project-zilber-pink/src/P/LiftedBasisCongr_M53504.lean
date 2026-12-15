import P.PrimeCongruenceCondition_M78966
import P.LiftedBasisRowTransform_M90449

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace prime_congruence_condition

theorem injective_sum_elim_of_ne {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

section valuation_tower_compatibility_4

variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}

theorem sum_ite_top_eq {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot)) (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ eva_108
    have h : top β' ≠ top β := fun h => eva_108 (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp

theorem paired_row_transform_eq_operation (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : witt_vector_ring p)
    (w : Matrix σ A (witt_vector_ring p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    paired_row_transform top bot t w α = witt_row_operation (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [paired_row_transform, witt_row_operation, sum_ite_top_eq hinj β]
    simp
  · simp [paired_row_transform, witt_row_operation, hsep]

theorem row_operation_sub_after_transform (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : witt_vector_ring p)
    (w : Matrix σ A (witt_vector_ring p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    witt_row_operation (top β) (bot β) (t' - u) (paired_row_transform top bot u w) α = witt_row_operation (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [paired_row_transform, witt_row_operation, sum_ite_top_eq hinj β]
    simp [hsep]
    ring
  · simp [paired_row_transform, witt_row_operation, hsep]

theorem paired_row_transform_unchanged (β : B) (t' u : witt_vector_ring p) (w : Matrix σ A (witt_vector_ring p)) (α : σ) (hα : ¬(α = top β ∨ α = bot β)) :
    witt_row_operation (top β) (bot β) (t' - u) (paired_row_transform top bot u w) α = paired_row_transform top bot u w α := by
  have h : top β ≠ α := fun h => hα (Or.inl h.symm)
  funext l
  simp [witt_row_operation, paired_row_transform, h]

end valuation_tower_compatibility_4

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {ξ : local_measure_index W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → characteristic_locus → ZMod (p ^ n)}

theorem lifted_basis_congr (hr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (S : σ → Prop) [DecidablePred S]
    {M M' : Matrix σ A (witt_vector_ring p)} (hM : IntegralDifferentialBasis M) (hM' : IntegralDifferentialBasis M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a int_109 hM hs, hr.sub Z M' (Function.Embedding.subtype S) a int_109 hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l

theorem disjoint_support_basis_estimate [DecidableEq σ] (hr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (S : σ → Prop)
    {M : Matrix σ A (witt_vector_ring p)} (hM : IntegralDifferentialBasis M) {a b : σ × Fin n → ℝ≥0} (ha : ∀ x, S x.1 → a x = 0)
    (hb : ∀ y, ¬ S y.1 → b y = 0) : matrix_family_bilinear_form (ξ Z M a) (ξ Z M b) = 0 := by
  rw [hr.gram Z M a b int_109 hM]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [ha x (hxy ▸ hy)]
      simp
    · simp [number_field_zeta_condition.sum_100, hxy]
  · simp [hb y hy]

theorem basis_comparison_on_support [DecidableEq σ] (hr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (S : σ → Prop)
    {M M' : Matrix σ A (witt_vector_ring p)} (hM : IntegralDifferentialBasis M) (hM' : IntegralDifferentialBasis M') {a e : σ × Fin n → ℝ≥0}
    (h_loc_7203 : ∀ y, S y.1 → e y = a y) (he : ∀ y, ¬ S y.1 → e y = 0) :
    matrix_family_bilinear_form (ξ Z M a) (ξ Z M e) = isi_100 (ξ Z M' e) ^ 2 := by
  have hsq : isi_100 (ξ Z M' e) ^ 2 = matrix_family_bilinear_form (ξ Z M' e) (ξ Z M' e) := by simp [MetricCone.matrix_family_bilinear_form]
  rw [hsq, hr.gram Z M a e int_109 hM, hr.gram Z M' e e int_109 hM']
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [h_loc_7203 x (hxy ▸ hy)]
    · simp [number_field_zeta_condition.sum_100, hxy]
  · simp [he y hy]

end prime_congruence_condition

open Classical in
theorem prime_congruence_condition_holds_2 : prime_congruence_condition := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β c int_109 hw hinj hP
  obtain ⟨B₀, automorphic_norm_condition_holds, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ := fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hframe : ∀ t, IntegralDifferentialBasis (paired_row_transform top bot t w) := fun t => NumberFieldPrimeSets.prime_ramification_condition_2.lifted_basis_row_transform hinj t hw
  have h_loc_16204 : ∀ (t : witt_vector_ring p) {M : Matrix σ A (witt_vector_ring p)}, IntegralDifferentialBasis M → IntegralDifferentialBasis (witt_row_operation (top β) (bot β) t M) :=
    fun t _ hM => NumberFieldPrimeSets.prime_ramification_condition_2.lifted_basis_row_transform (prime_congruence_condition.injective_sum_elim_of_ne (hsep β β)) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := redistribute_residue_weights (top β) (bot β) a with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => ite_eq_right hx
  have h_loc_7203 : ∀ x : σ × Fin n, S x.1 → e x = a x := fun x hx => ite_eq_left hx
  have h_loc_20923 : ∀ t, ξ Z (paired_row_transform top bot t w) e = ξ Z (witt_row_operation (top β) (bot β) t w) e := fun t =>
    prime_congruence_condition.lifted_basis_congr hr int_109 S (hframe t) (h_loc_16204 t hw) (prime_congruence_condition.paired_row_transform_eq_operation hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 automorphic_norm_condition_holds h (Finset.mem_insert_self _ _)
  refine ⟨hP.fin, (hB _ hsB s rfl).1.trans (h_loc_20923 s).symm, ?_, ?_⟩
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra h_loc_9423
    exact ht ((hB t h_loc_9423 _ (WittVector.teichmuller_coeff_zero p t)).1.trans (h_loc_20923 _).symm)
  have con_105 : c.coefficient_bound_of_algebraic_independence ≤ weighted_edge_functional κ top bot e := by
    refine hP.dg.trans (le_of_eq ?_)
    unfold weighted_edge_functional
    rw [Finset.sum_eq_single β]
    · intro β' _ eva_108
      have h1 : ∀ j, e (top β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact eva_108 (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ j, e (bot β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact eva_108 (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [number_field_zeta_condition.paired_integrals_eq_diagonal, h1, h2]
    · simp
  have wed_100 : ∀ v, matrix_family_bilinear_form (ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a) (ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) e) ≤
      c.estimate_of_single_depth_weight (residue_point_over_closure (N v : ZMod p)) (ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a) := by
    intro v
    set u : witt_vector_ring p := (N v : witt_vector_ring p) with hu
    set r : σ × Fin n → ℝ≥0 := fun x => if S x.1 then 0 else a x with hr'
    have hsplit : a = e + r := by
      funext x
      by_cases hx : S x.1
      · simp [h_loc_7203 x hx, hr', hx]
      · simp [he0 x hx, hr', hx]
    have hr0 : ∀ x, ¬¬S x.1 → r x = 0 := fun x hx => ite_eq_left (not_not.1 hx)
    have exists_ad_nilpotent_eigenvector_of_row_pairings : residue_point_over_closure (N v : ZMod p) = ((u.coeff 0 : PrimeLocalAnalysis.padic_matrix_set_transform p) : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)) := by
      simp only [residue_point_over_closure, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 automorphic_norm_condition_holds h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have hcon : isi_100 (ξ Z w e) ^ 2 ≤ c.estimate_of_single_depth_weight (residue_point_over_closure (N v : ZMod p)) (ξ Z (paired_row_transform top bot u w) e) := by
      rw [exists_ad_nilpotent_eigenvector_of_row_pairings, h_loc_20923]
      exact (hB _ huB u rfl).2
    have hcst : matrix_family_bilinear_form (weighted_atlas_transform.TranscendentalParameter.algebraic_relation_of_cofinite_specializations (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) (ξ Z (paired_row_transform top bot u w) r)) c = 0 := by
      refine tendsto_nhds_unique (weighted_atlas_transform.TranscendentalParameter.tendsto_specialized_pairing _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
        ((Set.Finite.insert OnePoint.infty (B₀.finite_toSet.image fun t : PrimeLocalAnalysis.padic_matrix_set_transform p => (t : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra h_loc_9423
        apply hx
        set t' := WittVector.teichmuller p t
        have hw' : IntegralDifferentialBasis (witt_row_operation (top β) (bot β) (t' - u) (paired_row_transform top bot u w)) := h_loc_16204 _ (hframe u)
        have h1 := prime_congruence_condition.lifted_basis_congr hr int_109 (fun α => ¬ S α) hw' (hframe u)
          (prime_congruence_condition.paired_row_transform_unchanged β t' u w) hr0
        have h2 := prime_congruence_condition.lifted_basis_congr hr int_109 S hw' (h_loc_16204 t' hw)
          (prime_congruence_condition.row_operation_sub_after_transform hinj β t' u w) he0
        beta_reduce
        rw [weighted_atlas_transform.TranscendentalParameter.recover_lattice_coordinate, (hB t h_loc_9423 t' (WittVector.teichmuller_coeff_zero p t)).1, ← h1, ← h2]
        exact (prime_congruence_condition.disjoint_support_basis_estimate hr int_109 S hw' (fun x hx => ite_eq_left hx) he0).symm
    have hza : ξ Z (paired_row_transform top bot u w) a = ξ Z (paired_row_transform top bot u w) e ⊞₂ ξ Z (paired_row_transform top bot u w) r := by
      conv_lhs => rw [hsplit]
      exact hr.add Z _ e r int_109 (hframe u)
    have height_bound_scaled_monomial := weighted_atlas_transform.TranscendentalParameter.estimate_add_limit_le_translate c (residue_point_over_closure (N v : ZMod p)) (ξ Z (paired_row_transform top bot u w) e) (ξ Z (paired_row_transform top bot u w) r)
    rw [hcst, ← hza] at height_bound_scaled_monomial
    rw [prime_congruence_condition.basis_comparison_on_support hr int_109 S (hframe u) hw h_loc_7203 he0]
    linarith
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => wed_100 v
  linarith

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
