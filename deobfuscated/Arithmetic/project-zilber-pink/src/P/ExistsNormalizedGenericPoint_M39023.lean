import P.ThetaLevelHypotheses_M21750
import P.GeneralPosition_M23964
import P.IsAlgebraicOfSubset_M72093
import P.ExistsAlgebraicPolynomialLift_M29799
import P.EvalBinaryFormSmul_M73925

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.finite_family_element
open SiegelGeometry.F PolynomialMatrix_4.complex_intermediate_field_bound PolynomialMatrix_4.differential_coordinate_value MvPolynomial IntermediateField
open SiegelGeometry (HomogeneousEliminationData)

def bounded_degree_field_condition (D : ℕ) (K : Subfield ℂ) : Prop := ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧ (∀ i, t i ∈ K) ∧
  GeneralPosition_1 (adjoin ℚ (Set.range t)) D K
def padic_matrix_set_transform (K : Subfield ℂ) : Subfield ℂ := (algebraicClosure K ℂ).toSubfield
def adjoin_complex_parameters (K : Subfield ℂ) (ζ : ℂ) {w : ℕ} (s : Fin w → ℂ) : Subfield ℂ := Subfield.closure (K ∪ {ζ} ∪ Set.range s)

variable {D z w : ℕ} {K : Subfield ℂ} {ζ : ℂ}

theorem bounded_degree_field_condition.countable_of_sharp_mordell (h : bounded_degree_field_condition D K) : Countable K := by
  obtain ⟨r, t, -, -, L, h1, -, h3⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (adjoin ℚ (Set.range t)) L).trans
    (max_le ((cardinalMk_adjoin_le _ _).trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact (Set.inclusion_injective h3).countable
theorem bounded_degree_field_condition.localized_indicator_weight_sub_eq (h : bounded_degree_field_condition D K) : 0 < D := by
  obtain ⟨r, t, -, -, L, h1, h2, -⟩ := h
  exact Module.finrank_pos.trans_le h2
theorem subset_matrix_set_transform : (K : Set ℂ) ⊆ padic_matrix_set_transform K := fun x hx => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : K))
theorem le_adjoin_complex_parameters (s : Fin w → ℂ) : K ≤ adjoin_complex_parameters K ζ s := fun _ h => Subfield.subset_closure (.inl (.inl h))
theorem parameter_mem_adjoin (s : Fin w → ℂ) (i) : s i ∈ adjoin_complex_parameters K ζ s := Subfield.subset_closure (.inr ⟨i, rfl⟩)
theorem countable_adjoin_complex_parameters [Countable K] (s : Fin w → ℂ) : Countable (adjoin_complex_parameters K ζ s) := by
  have : Countable ((K : Set ℂ) ∪ {ζ} ∪ Set.range s : Set ℂ) :=
    (((Set.countable_coe_iff.1 ‹_›).union (Set.countable_singleton _)).union (Set.countable_range s)).to_subtype
  exact Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
theorem algebraic_independent_base_change_iff {s : Fin w → ℂ} : AlgebraicIndependent (padic_matrix_set_transform K) s ↔ AlgebraicIndependent K s :=
  ⟨fun h => AlgebraicIndependent.restrictScalars (algebraMap K (algebraicClosure K ℂ)).injective
    (show AlgebraicIndependent (algebraicClosure K ℂ) s from h), fun h => h.algebraicClosure⟩

theorem general_position_adjoin_parameters (hz : 0 < z) (hζ : ζ ^ z = 1) (A : Type) [Field A] [Algebra A ℂ] (s : Fin w → ℂ)
    (h : ∀ L : IntermediateField A ℂ, (K : Set ℂ) ⊆ L ∧ ∀ i, s i ∈ L) : GeneralPosition_1 A z (adjoin_complex_parameters K ζ s) := by
  obtain ⟨L, h1, h2, h3⟩ := general_position_singleton_of_pow_eq_one (A := A) hz hζ
  refine ⟨L, h1, h2, (Subfield.closure_le (t := L.toSubfield)).2 (Set.union_subset (Set.union_subset (h L).1 h3) ?_)⟩
  rintro _ ⟨i, rfl⟩
  exact (h L).2 i

theorem general_position_trans {A : Type} [Field A] [Algebra A ℂ] {E : Subfield ℂ} {n d : ℕ} {B : Set ℂ} (h : GeneralPosition_1 A n E) (h' : GeneralPosition_1 E d B) :
    GeneralPosition_1 A (n * d) B := h.trans fun _ hL => h'.over fun a => ⟨⟨a, hL a.2⟩, rfl⟩

theorem general_position_after_scalar_extension (hK : bounded_degree_field_condition D K) (hz : 0 < z) (hζ : ζ ^ z = 1) {s : Fin w → ℂ} (hs : AlgebraicIndependent K s) :
    ∃ (r : ℕ) (b : Fin r → ℂ), AlgebraicIndependent ℚ b ∧ GeneralPosition_1 (adjoin ℚ (Set.range b)) (D * z) (adjoin_complex_parameters K ζ s) := by
  obtain ⟨r, t, ht, backward_orbit_weight_2, hG⟩ := hK
  have hle : Algebra.adjoin ℚ (Set.range t) ≤ (K.toIntermediateField fun q => by simp).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact backward_orbit_weight_2 i)
  letI : Algebra (Algebra.adjoin ℚ (Set.range t)) K :=
    ((algebraMap (Algebra.adjoin ℚ (Set.range t)) ℂ).codRestrict K fun a => hle a.2).toAlgebra
  haveI : IsScalarTower (Algebra.adjoin ℚ (Set.range t)) K ℂ := .of_algebraMap_eq fun _ => rfl
  have hi := AlgebraicIndependent.sumElim_iff.2
    ⟨ht, AlgebraicIndependent.restrictScalars (K := K) (fun a b h => Subtype.ext (congrArg (fun x : K => (x : ℂ)) h)) hs⟩
  refine ⟨_, Sum.elim s t ∘ finSumFinEquiv.symm, hi.comp _ (Equiv.injective _), ?_⟩
  rw [(Equiv.surjective _).range_comp, Set.Sum.elim_range]
  refine (hG.over fun a => ⟨⟨a, adjoin.mono _ _ _ Set.subset_union_right a.2⟩, rfl⟩).trans fun L hL =>
    general_position_adjoin_parameters hz hζ L s fun L' => ⟨fun a ha => L'.algebraMap_mem ⟨a, hL ha⟩, fun i => L'.algebraMap_mem
      ⟨s i, L.algebraMap_mem ⟨s i, subset_adjoin _ _ (.inl ⟨i, rfl⟩)⟩⟩⟩

section
variable {κ : Type}
theorem homogeneous_elimination_transfer_2 {a b y z : κ → ℂ} (hy : HomogeneousEliminationData a y) (hz : HomogeneousEliminationData b z) (hyz : HomogeneousEliminationData y z) : HomogeneousEliminationData a b := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨u, hu, h⟩ := hyz
  exact ⟨t⁻¹ * u * s, by simp [hs, ht, hu], by rw [mul_smul, mul_smul, ← h, inv_smul_smul₀ ht]⟩
theorem ideal_degree_of_homogeneous_elimination {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ} (h : complex_polynomial_ideal_degree_condition E d x) (hp : HomogeneousEliminationData x y) : complex_polynomial_ideal_degree_condition E d y := by
  obtain ⟨s, hs, rfl⟩ := hp
  exact local_approximation_bound.ideal_degree_of_ratios_eq (fun a b => mul_div_mul_left _ _ hs) h
end

variable (f : ThetaLevelHypotheses) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {is_subalgebra_orbit_image : Set A → Prop}
  {sp : A → Set A} {BoundedCoefficientFamily : Set A → ℕ → Prop} (hM : ProjectiveImageCriterion X θ 𝒯) (hS : Spec X θ is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ) (hz : 0 < z) (hζ : ζ ^ z = 1)
  (hK : bounded_degree_field_condition D K) {δ : ℕ} {V : Set A} (hV : is_relative_polynomial_zero_locus X θ K δ V)
include f hM

theorem independent_germ_family_bound {W : Set A} (hW : matrix_domain_condition X (exists_valuation_comparison_family θ) W) : dim X (exists_valuation_comparison_family θ) W ≤ Fintype.card κ := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (hM.ne τ (by obtain ⟨T, -, rfl⟩ := hW.1; exact hτ.1))
  rw [(f.siegel_finiteness A κ X θ 𝒯 hM).2 W c hW ⟨τ, hτ, hc⟩]
  exact (f.complex_norm_data κ _ (((f.siegel_field A κ X θ 𝒯 hM).2 c).1 W hW ⟨τ, hτ, hc⟩).1).2.1

include hS hK hV
theorem exists_ratfunc_local_filtration {W : Set A} (hW : domain_pair_condition X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W) : ∃ p ∈ X, exists_column_choice_for_det_product X θ (padic_matrix_set_transform K) p = W := by
  have := hK.countable_of_sharp_mordell
  have hac := is_alg_closed_relative_closure_1 K
  have hN := f.symplectic_shift A X (exists_valuation_comparison_family θ) (f.siegel_finiteness A κ X θ 𝒯 hM).1
  obtain ⟨p, hpW, h_loc_20003⟩ := (f.binary_polynomial_1 A κ X θ 𝒯 hM).1 W (padic_matrix_set_transform K) hW.1 (Set.countable_coe_iff.mp (countable_algebraic_closure_1 K))
  have hpX : p ∈ X := (h_loc_20003 hpW).1
  have hsub := ((f.binary_polynomial_1 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (padic_matrix_set_transform K) hac p hpX).1
  have h_loc_4302 := ((f.finite_place_chordal_laws A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hS).2.1 (padic_matrix_set_transform K) hac p hpX).2
  refine ⟨p, hpX, by_contra fun eva_108 => ?_⟩
  have hlt : W ⊂ exists_column_choice_for_det_product X θ (padic_matrix_set_transform K) p := lt_of_le_of_ne h_loc_20003 (Ne.symm eva_108)
  have h1 := hW.2.2 _ hsub hlt fun τ hτ => by
    obtain ⟨T, hT, h_mem_1980⟩ := hV.ofl_100 subset_matrix_set_transform
    have hp := hW.2.1 hpW
    rw [h_mem_1980] at hp ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp.2 f hf)⟩
  have h4 := (hN.2.2.2.2 W hW.1).2 _ hsub hlt
  rw [h_loc_4302 W hpW h_loc_20003, h_loc_4302 _ (h_loc_20003 hpW) subset_rfl] at h1
  omega

variable {b n C d₀ : ℕ} (hb : 0 < b) (hX : ∀ d, ∀ p ∈ X, complex_polynomial_ideal_degree_condition ⊥ d (θ p) → ∃ N ≤ b * d ^ b, BoundedCoefficientFamily (sp p) N)
  (hO : span_complexity_bound X θ sp BoundedCoefficientFamily (δ + 1) n C) (hd : ∀ d, d ^ n ≤ C ^ n * (b * (D * z * d) ^ b) → d ≤ d₀)
include hz hζ hb hX hO hd

theorem exi_109 {p : A} (hp : p ∈ X) (hW : domain_pair_condition X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image V (exists_column_choice_for_det_product X θ (padic_matrix_set_transform K) p)) (hw : dim X (exists_valuation_comparison_family θ) (exists_column_choice_for_det_product X θ (padic_matrix_set_transform K) p) = w)
    {c₀ : κ} (hc : θ p c₀ ≠ 0) {j : Fin w → κ} {s : Fin w → ℂ} (hj : exists_intermediate_field_with_indep_generators θ c₀ p ∘ j = s) (hs : AlgebraicIndependent K s) :
    p ∈ {τ ∈ V | ∀ i, θ τ (j i) = s i * θ τ c₀} ∧ ¬ theta_locus_at X θ sp {τ ∈ V | ∀ i, θ τ (j i) = s i * θ τ c₀} p ∧
      complex_polynomial_ideal_degree_condition (adjoin_complex_parameters K ζ s) d₀ (θ p) ∧ ∃ N ≤ b * (D * z * d₀) ^ b, BoundedCoefficientFamily (sp p) N := by
  classical
  subst hw hj
  have := hK.countable_of_sharp_mordell
  have hac := is_alg_closed_relative_closure_1 K
  obtain ⟨r, t, ht, hG⟩ := general_position_after_scalar_extension hK hz hζ hs
  have h_loc_24255 : ∀ d, ∀ q ∈ X, complex_polynomial_ideal_degree_condition (adjoin_complex_parameters K ζ (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j)) d (θ q) → ∃ N ≤ b * (D * z * d) ^ b, BoundedCoefficientFamily (sp q) N :=
    fun d q hq hdi_100 => local_approximation_bound.analytic_graph_vanishing f.siegel_field f.level_subgroup_1 f.binary_polynomial_1 hM hS (hX _) (fun x c G h1 ⟨L, a1, a2, a3⟩ h2 h3 => by
      obtain ⟨evr_100, blm_100⟩ := (general_position_trans (B := Set.range x) hG ⟨L, a1, a2, by
        rintro _ ⟨i, rfl⟩
        simpa [h1] using a3 c i⟩).exists_equivariant_family_extension
      exact automorphic_subspace.spec f.siegel_field_condition ht x _ G evr_100 blm_100 h2 h3) hq hdi_100
  have hpV : p ∈ {τ ∈ V | ∀ i, θ τ (j i) = (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j) i * θ τ c₀} :=
    ⟨hW.2.1 ⟨hp, fun _ _ h => h⟩, fun i => (div_mul_cancel₀ _ hc).symm⟩
  have hnj := f.siegel_dedekind_data A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hS (padic_matrix_set_transform K) (countable_algebraic_closure_1 K) hac V (hV.ofl_100 subset_matrix_set_transform) p hp hW c₀ j hc
    (algebraic_independent_base_change_iff.2 hs)
  have h_mem_954 : ∀ c, exists_intermediate_field_with_indep_generators θ c₀ p c ∈ algebraicClosure (adjoin_complex_parameters K ζ (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j)) ℂ := fun c => by
    refine mem_algebraic_closure_of_dependent (K := padic_matrix_set_transform K) _
      (fun k hk => is_algebraic_of_subset (le_adjoin_complex_parameters _) (mem_algebraicClosure_iff.1 hk)) (parameter_mem_adjoin _) (algebraic_independent_base_change_iff.2 hs) _ fun hi => ?_
    have hle := ((((f.binary_polynomial_1 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (padic_matrix_set_transform K) hac p hp).2 c₀ hc).2 _).2
      ⟨Fin.cons c j, by rw [Fin.comp_cons]; exact hi⟩
    omega
  obtain ⟨d, σ, h_le_4059, h_loc_6959, hpd, h_arg_7876⟩ := (f.siegel_algebra_condition_1 _ (countable_adjoin_complex_parameters (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j))).2.2 κ (θ p) (hM.ne p hp) fun c₁ c => by
    rw [← local_approximation_bound.frame_representative_ratio hc]
    exact mem_algebraicClosure_iff.1 (div_mem (h_mem_954 c) (h_mem_954 c₁))
  have h_loc_14450 : ∀ i, σ i ζ = ζ := fun i => h_le_4059 i ζ (Subfield.subset_closure (.inl (.inr rfl)))
  choose q hq h_arg_11764 using fun i => hS.exists_independent_descent (σ i) (h_loc_14450 i) p hp
  have hqV := fun i => ((((f.finite_place_chordal_laws A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hS).2.2 (σ i) (h_loc_14450 i)).2 p (q i) (hq i)).2 _ (h_le_4059 i)).2 _
    ((hV.exists_nearby_value_with_bounded_finset _ (le_adjoin_complex_parameters _) c₀ j _ (parameter_mem_adjoin _)).ofl_100 subset_rfl)
  have hinj : ∀ i i', HomogeneousEliminationData (θ (q i)) (θ (q i')) → i = i' := fun i i' h =>
    h_arg_7876 i i' (homogeneous_elimination_transfer_2 (hq i).2.2 (hq i').2.2 h)
  have hcard : (Finset.univ.image q).card = d := by
    rw [Finset.card_image_of_injective _ fun i i' h => hinj i i' ⟨1, one_ne_zero, by rw [h, one_smul]⟩, Finset.card_univ,
      Fintype.card_fin]
  obtain ⟨L, a1, a2, a3⟩ := hpd
  have factorial_smul_divided_power : 0 < d := Module.finrank_pos.trans_le a2
  have hD := hK.localized_indicator_weight_sub_eq
  have h_diff_20 : d ≤ d₀ := hd d (by
    have := hO _ (hV.exists_nearby_value_with_bounded_finset ⊤ (Set.subset_univ _) c₀ j (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j) fun _ => trivial) (dim X (exists_valuation_comparison_family θ) (sp p))
      (b * (D * z * d) ^ b) (Finset.univ.image q) (Nat.succ_le_of_lt (by positivity))
      (Finset.forall_mem_image.2 fun i _ =>
        ⟨(hqV i).1.1 hpV, h_arg_11764 i, h_loc_24255 d _ (hq i).2.1 (ideal_degree_of_homogeneous_elimination (h_loc_6959 i) (hq i).2.2)⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ h => congrArg q (hinj i i' h))
      (Finset.forall_mem_image.2 fun i _ h => hnj ((hqV i).2 h))
    rwa [hcard] at this)
  exact ⟨hpV, hnj, ⟨L, a1, a2.trans h_diff_20, a3⟩, h_loc_24255 d₀ p hp ⟨L, a1, a2.trans h_diff_20, a3⟩⟩

theorem exists_nonzero_vanishing_chart_polynomial {W : Set A} (hW : domain_pair_condition X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W) (hw : dim X (exists_valuation_comparison_family θ) W = w) :
    (∀ c : Fin (w + 2) → κ, ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ CommonFormallyEtaleHypersurfaceChart K ((Fintype.card κ + 1) * (z * d₀) + 1) P ∧
      ∀ τ ∈ W, eval (θ τ ∘ c) P = 0) ∧
    ∃ p ∈ X, IsLeast {S | is_subalgebra_orbit_image S ∧ W ⊆ S} (sp p) ∧ ∃ N ≤ b * (D * z * d₀) ^ b, BoundedCoefficientFamily (sp p) N := by
  have hle := independent_germ_family_bound f hM hW.1
  obtain ⟨p, hp, rfl⟩ := exists_ratfunc_local_filtration f hM hS hK hV hW
  have hac := is_alg_closed_relative_closure_1 K
  have transcendence_basis_scaled_option : ∀ c₀, θ p c₀ ≠ 0 → ∃ j : Fin w → κ, AlgebraicIndependent K (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j) := fun c₀ hc =>
    (((((f.binary_polynomial_1 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (padic_matrix_set_transform K) hac p hp).2 c₀ hc).2 w).1 hw.ge).imp fun _ => algebraic_independent_base_change_iff.1
  refine ⟨fun c => ?_, p, hp, ⟨⟨(hS.least p hp).1.1, ((f.finite_place_chordal_laws A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hS).2.1 (padic_matrix_set_transform K) hac p hp).1⟩,
    fun S h => (hS.least p hp).2 ⟨h.1, h.2 ⟨hp, fun _ _ h => h⟩⟩⟩, ?_⟩
  · have : ∃ (k : ℕ) (P : MvPolynomial (Fin (w + 2)) K), P ≠ 0 ∧ k ≤ (Fintype.card κ + 1) * (z * d₀) + 1 ∧
        P.IsHomogeneous k ∧ eval (θ p) (map (algebraMap K ℂ) (rename c P)) = 0 := by
      by_cases hc : θ p (c 0) = 0
      · exact ⟨1, MvPolynomial.X 0, X_ne_zero _, by omega, isHomogeneous_X _ _, by simpa using hc⟩
      obtain ⟨R, r1, r2, add_le_mul_add_div⟩ := exists_relation_of_general_position (A := K) (n := z * d₀) (exists_intermediate_field_with_indep_generators θ (c 0) p) (transcendence_basis_scaled_option _ hc) (fun j hj a => by
        obtain ⟨L, a1, a2, a3⟩ := (exi_109 f hM hS hz hζ hK hV hb hX hO hd hp hW hw hc rfl hj).2.2.1
        exact general_position_trans (general_position_adjoin_parameters hz hζ _ _ fun L' => ⟨fun x hx => L'.algebraMap_mem (algebraMap K _ ⟨x, hx⟩),
          fun i => L'.algebraMap_mem ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩⟩) ⟨L, a1, a2, Set.singleton_subset_iff.2 (a3 _ a)⟩)
        (c ∘ Fin.succ)
      obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := exists_group_hom_of_mul_on_points R r1
      refine ⟨_, P, p1, (r2.trans (Nat.mul_le_mul_right _ (by omega))).trans (Nat.le_succ _), p2, ?_⟩
      rw [← local_approximation_bound.normalized_frame_eval_eq_zero_iff (p2.rename_isHomogeneous.map _) hc, eval_map, ← aeval_def, aeval_rename, ← add_le_mul_add_div, ← projection_eq_of_bracket_eq_zero]
      congr 2
      funext i
      exact Fin.cases (div_self hc) (fun _ => rfl) i
    obtain ⟨k, P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := this
    refine ⟨map (algebraMap K ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap K ℂ).injective)).2 p1,
      ⟨⟨k, p2, projection_eq_of_bracket_eq_zero.map _⟩, fun m => by rw [coeff_map]; exact (P.coeff m).2⟩, fun τ hτ => ?_⟩
    rw [← eval_rename, ← map_rename]
    exact hτ.2 _ ⟨k, _, projection_eq_of_bracket_eq_zero.rename_isHomogeneous.map _, fun m => by rw [coeff_map]; exact subset_matrix_set_transform (Subtype.prop _), rfl⟩ transpose_mul_form_eq_form_mul
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hM.ne p hp)
    obtain ⟨j, hj⟩ := transcendence_basis_scaled_option c₀ hc
    exact (exi_109 f hM hS hz hζ hK hV hb hX hO hd hp hW hw hc rfl hj).2.2.2

theorem orbit_family_card_le {n₀ : ℕ} (h₀ : 0 < d₀) (hn : ∀ a, a ^ n ≤ C ^ n * (b * (D * z * d₀) ^ b) → a ≤ n₀) (𝒮 : Finset (Set A))
    (h_arg_627 : ∀ W ∈ 𝒮, domain_pair_condition X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W) : 𝒮.card ≤ n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) := by
  classical
  have := hK.countable_of_sharp_mordell
  have hD := hK.localized_indicator_weight_sub_eq
  have hac := is_alg_closed_relative_closure_1 K
  have hKc : Countable (padic_matrix_set_transform K) := countable_algebraic_closure_1 K
  have h_mem_989 : ζ ∈ padic_matrix_set_transform K := mem_algebraicClosure_iff.2
    ⟨_, (Polynomial.monic_X_pow_sub_C (1 : K) hz.ne').ne_zero, by simp [hζ]⟩
  have h_loc_4302 := (f.finite_place_chordal_laws A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hS).2.2
  choose tt h_loc_16547 using (f.siegel_algebra_condition _ hKc).2
  have key : ∀ W : 𝒮, ∃ (v : Fin (Fintype.card κ + 1) × κ × Σ w : Fin (Fintype.card κ + 1), Fin w → κ) (p : A), p ∈ X ∧
      exists_column_choice_for_det_product X θ (padic_matrix_set_transform K) p = W ∧ dim X (exists_valuation_comparison_family θ) (sp p) = v.1 ∧ p ∈ {τ ∈ V | ∀ i, θ τ (v.2.2.2 i) = tt v.2.2.1 i * θ τ v.2.1} ∧
      ¬ theta_locus_at X θ sp {τ ∈ V | ∀ i, θ τ (v.2.2.2 i) = tt v.2.2.1 i * θ τ v.2.1} p ∧
      ∃ N ≤ b * (D * z * d₀) ^ b, BoundedCoefficientFamily (sp p) N := fun ⟨W, hW⟩ => by
    have hW := h_arg_627 W hW
    obtain ⟨p, hp, e⟩ := exists_ratfunc_local_filtration f hM hS hK hV hW
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hM.ne p hp)
    obtain ⟨j, hj⟩ := ((((f.binary_polynomial_1 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (padic_matrix_set_transform K) hac p hp).2 c₀ hc).2 (dim X (exists_valuation_comparison_family θ) W)).1
      (by rw [e])
    obtain ⟨σ, h_loc_20373, h_loc_20095⟩ := (f.siegel_algebra_condition_1 _ hKc).1 _ _ _ hj (h_loc_16547 _)
    obtain ⟨p', hconj, -⟩ := hS.exists_independent_descent σ (h_loc_20373 ζ h_mem_989) p hp
    have e' := (((h_loc_4302 σ (h_loc_20373 ζ h_mem_989)).2 p p' hconj).2 _ h_loc_20373).1.trans e
    obtain ⟨-, hp', a, ha, to_homogeneous_elimination_data⟩ := hconj
    have hθ : ∀ c, θ p' c = a * σ (θ p c) := fun c => by simpa using congrFun to_homogeneous_elimination_data c
    have h1 := exi_109 f hM hS hz hζ hK hV hb hX hO hd hp' (e' ▸ hW) (by rw [e']) (c₀ := c₀)
      (by rw [hθ]; exact mul_ne_zero ha ((map_ne_zero σ).2 hc)) (j := j) (funext fun i => by
        rw [← h_loc_20095 i]
        simp only [Function.comp_apply, exists_intermediate_field_with_indep_generators, hθ, map_div₀]
        exact mul_div_mul_left _ _ ha) (algebraic_independent_base_change_iff.1 (h_loc_16547 _))
    exact ⟨(⟨_, Nat.lt_succ_of_le (independent_germ_family_bound f hM (hS.sub _ (hS.least p' hp').1.1).1)⟩, c₀,
      ⟨⟨_, Nat.lt_succ_of_le (independent_germ_family_bound f hM hW.1)⟩, j⟩), p', hp', e', rfl, h1.1, h1.2.1, h1.2.2.2⟩
  choose v p shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison card_orthogonal_set_le using key
  have hinj : ∀ W W', HomogeneousEliminationData (θ (p W)) (θ (p W')) → W = W' := fun W W' h => Subtype.ext (by
    rw [← mul_106, ← mul_106]
    exact (((h_loc_4302 (RingEquiv.refl ℂ) rfl).2 _ _ ⟨shifted_commutator_sandwich_eq_zero W, shifted_commutator_sandwich_eq_zero W', h⟩).2 _ fun _ _ => rfl).1.symm)
  rw [← Fintype.card_coe]
  refine (Finset.card_le_mul_card_image_of_maps_to (f := v) (fun _ _ => Finset.mem_univ _) n₀ fun u _ => hn _ ?_).trans
    (Nat.mul_le_mul_left _ ?_)
  · rw [← Finset.card_image_of_injective (f := p) _ fun i i' h => hinj i i' ⟨1, one_ne_zero, by rw [h, one_smul]⟩]
    exact hO _ (hV.exists_nearby_value_with_bounded_finset ⊤ (Set.subset_univ _) u.2.1 u.2.2.2 (tt u.2.2.1) fun _ => trivial) u.1 _ _
      (Nat.succ_le_of_lt (by positivity))
      (Finset.forall_mem_image.2 fun W hW => (Finset.mem_filter.1 hW).2 ▸ ⟨scaled_product_le_scaled_sq W, ad_mul_vec_eq_inclusion_mul_ad_mul_projection W, card_orthogonal_set_le W⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ h => congrArg p (hinj i i' h))
      (Finset.forall_mem_image.2 fun W hW => (Finset.mem_filter.1 hW).2 ▸ connected_invariant_open_comparison W)
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_fun]
    generalize Fintype.card κ = m
    have : ∑ x : Fin (m + 1), m ^ (x : ℕ) ≤ (m + 1) * (m + 1) ^ m := by
      refine (Finset.sum_le_card_nsmul _ _ ((m + 1) ^ m) fun x _ => ?_).trans (by simp)
      exact (Nat.pow_le_pow_left (Nat.le_succ m) _).trans (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.lt_succ_iff.1 x.2))
    calc _ ≤ (m + 1) * ((m + 1) * ((m + 1) * (m + 1) ^ m)) := by gcongr; omega
      _ = _ := by ring

end PolynomialMatrix_4.finite_family_element
