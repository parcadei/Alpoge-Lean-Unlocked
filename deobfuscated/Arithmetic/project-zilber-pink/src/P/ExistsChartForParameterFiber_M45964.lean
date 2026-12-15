import P.ArithmeticFunctionFamily_M02216
import P.AevalRenameOption_M50168
import P.TwoSidedPhaseProductIdentity_M90598
import P.PrimeIdealExtensionStep_M77978
import P.NumberFieldValuationConditionHolds_M35202
import P.ValueDirectSumGeLogCard_M06560
import P.AlgebraicRelationOfCofiniteSpecializat_M35541
import P.ConeConditionOfPrimeWindows_M71663

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.U.arithmetic_family_polynomial_lifting
open SiegelGeometry MvPolynomial Finset differential_continuity_condition_7.indexed_substitution_condition
open differentiable_map_condition_3 (total_degree_aeval_le_sq)

variable {A κ L : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} [Field L] [Algebra ℂ L] {n : ℕ}

omit [Fintype κ] in
theorem eval_weighted_homogeneous_scale {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) {y : κ → L} {u : L} (hu : u ≠ 0) :
    aeval (fun c => y c / u) Q = 0 ↔ aeval y Q = 0 := by
  simp only [div_eq_inv_mul]
  rw [PolynomialMatrix_4.X.eval_homogeneous_mul_2 hQ, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hu))]

omit [Fintype κ] in
theorem mem_vanishing_ideal_of_homogeneous {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) (c₀ : κ) {W : Set A}
    (h : ∀ τ ∈ W, eval (θ τ) Q = 0) : Q ∈ F.vanishing_of_homogeneous_saturation θ c₀ W := by
  rintro _ ⟨τ, hτ, rfl⟩
  exact (eval_weighted_homogeneous_scale hQ hτ.2).2 (h τ hτ.1)

omit [Fintype κ] in
theorem exists_finite_submodule_presentation {V W : Set A} (hV : F.Closed_1 Y (F.exists_valuation_comparison_family θ) V) (hW : F.Closed_1 Y (F.exists_valuation_comparison_family θ) W) (h : ∀ (Q : MvPolynomial κ ℂ) k,
    Q.IsHomogeneous k → (∀ τ ∈ V, eval (θ τ) Q = 0) → ∀ τ ∈ W, eval (θ τ) Q = 0) : W ⊆ V := by
  obtain ⟨T, h1, rfl⟩ := hV
  obtain ⟨T', -, rfl⟩ := hW
  refine fun τ hτ => ⟨hτ.1, fun f hf => ?_⟩
  obtain ⟨k, P, a, -, rfl⟩ := h1 hf
  exact h P k a (fun τ' b => b.2 _ hf) τ hτ

def rational_matrix_bound_base (c₀ : κ) (f : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ k ∈ range (f.totalDegree + 1), X c₀ ^ (f.totalDegree + 1 - k) * homogeneousComponent k f

omit [Fintype κ] in
theorem homogenization_degree_successor (c₀ : κ) (f : MvPolynomial κ ℂ) : (rational_matrix_bound_base c₀ f).IsHomogeneous (f.totalDegree + 1) :=
  IsHomogeneous.sum _ _ _ fun k hk => by
    have := (isHomogeneous_X_pow (R := ℂ) c₀ (f.totalDegree + 1 - k)).mul (homogeneousComponent_isHomogeneous k f)
    rwa [Nat.sub_add_cancel (mem_range.1 hk).le] at this

omit [Fintype κ] in
theorem eval_weighted_degree_sum {c₀ : κ} (f : MvPolynomial κ ℂ) {y : κ → L} (h : y c₀ ≠ 0) :
    aeval y (rational_matrix_bound_base c₀ f) = 0 ↔ aeval (fun c => y c / y c₀) f = 0 := by
  rw [← eval_weighted_homogeneous_scale (homogenization_degree_successor c₀ f) h, rational_matrix_bound_base, map_sum]
  simp only [map_mul, map_pow, aeval_X, div_self h, one_pow, one_mul]
  rw [← map_sum, sum_homogeneousComponent]

omit [Fintype κ] in
theorem eval_zero_of_saturation_mem {c₀ : κ} {f : MvPolynomial κ ℂ} (h : f ∈ F.vanishing_of_homogeneous_saturation θ c₀ Y) : ∀ τ ∈ Y, eval (θ τ) (rational_matrix_bound_base c₀ f) = 0 := fun τ hτ => by
  by_cases u : θ τ c₀ = 0
  · rw [rational_matrix_bound_base, map_sum]
    exact sum_eq_zero fun k hk => by
      rw [map_mul, map_pow, eval_X, u, zero_pow (Nat.sub_ne_zero_of_lt (mem_range.1 hk)), zero_mul]
  · exact (eval_weighted_degree_sum f u).2 (h _ ⟨τ, ⟨hτ, u⟩, rfl⟩)

omit [Fintype κ] in
theorem homogeneous_prod_variables (T : Finset κ) : (∏ i ∈ T, X i : MvPolynomial κ ℂ).IsHomogeneous (∑ _i ∈ T, 1) :=
  IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_X ℂ i

theorem exists_chart_for_parameter_fiber (fx : ThetaLevelHypotheses) (hM : F.ProjectiveImageCriterion Y θ 𝒯) {y : κ → L} {c₀ : κ} {T : Finset κ} (h0 : y c₀ ≠ 0) (hT : T ∈ 𝒯)
    (h1 : aeval y (∏ i ∈ T, X i : MvPolynomial κ ℂ) ≠ 0) {𝓔 : Set (MvPolynomial κ ℂ)}
    (h2 : ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∏ i ∈ T, x i ≠ 0 → ∃ τ ∈ Y, θ τ c₀ ≠ 0 ∧ F.exists_intermediate_field_with_indep_generators θ c₀ τ = x)
    (h3 : ∀ f ∈ 𝓔, aeval y (rational_matrix_bound_base c₀ f) = 0) : ∃ V, F.matrix_domain_condition Y (F.exists_valuation_comparison_family θ) V ∧ total_degree_aeval_le_sq ℂ y ≤ F.dim Y (F.exists_valuation_comparison_family θ) V + 1 ∧
      ∀ (Q : MvPolynomial κ ℂ) k, Q.IsHomogeneous k → (aeval y Q = 0 ↔ ∀ τ ∈ V, eval (θ τ) Q = 0) := by
  obtain ⟨P, hP, p0⟩ : ∃ P : Ideal (MvPolynomial κ ℂ), (∀ G, G ∈ P ↔ aeval (fun c => y c / y c₀) G = 0) ∧ P.IsPrime :=
    ⟨RingHom.ker (aeval fun c => y c / y c₀), fun _ => Iff.rfl, RingHom.ker_isPrime _⟩
  have p1 : ∏ i ∈ T, X i ∉ P := fun h => h1 ((eval_weighted_homogeneous_scale (homogeneous_prod_variables T) h0).1 ((hP _).1 h))
  obtain ⟨v1, v2⟩ := (((fx.siegel_field A κ Y θ 𝒯 hM).2 c₀).2 P fun G g => (p0.mem_or_mem (p0.isRadical
    ((vanishingIdeal_zeroLocus_eq_radical (K := ℂ) P).le fun x hx => by
      rw [map_mul]
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun u => ?_)
      obtain ⟨τ, a, b, rfl⟩ := h2 x (fun f hf => hx f ((hP f).2 ((eval_weighted_degree_sum f h0).1 (h3 f hf)))) (by simpa using u)
      exact g _ ⟨τ, ⟨a, b⟩, rfl⟩))).resolve_left p1).2 p0 ⟨T, hT, p1⟩
  refine ⟨_, v1, ?_, fun Q k hQ => ⟨fun h τ hτ => hτ.2 Q ((hP Q).2 ((eval_weighted_homogeneous_scale hQ h0).2 h)) k hQ,
    fun h => (eval_weighted_homogeneous_scale hQ h0).1 ((hP Q).1 (v2.le (mem_vanishing_ideal_of_homogeneous hQ c₀ h)))⟩⟩
  rw [(fx.siegel_finiteness A κ Y θ 𝒯 hM).2 _ c₀ v1 (by_contra fun u => p0.ne_top ((Ideal.eq_top_iff_one _).2 (v2.le (by
    rintro _ ⟨τ, hτ, rfl⟩
    exact absurd ⟨τ, hτ⟩ u)))), v2]
  obtain ⟨I, -, ist_101, ite_101⟩ := AnalyticFieldExtensions_2.R.exists_integer_basis_of_coeff_bound (k := ℂ) fun c => y c / y c₀
  have a1 : I.card ≤ F.exists_primitive_element_over_basis P := ((fx.complex_norm_data κ P p0).1 _).2 ⟨fun j => I.equivFin.symm j, fun R h => by
    have := (hP _).1 h
    rw [aeval_rename] at this
    exact (ist_101.comp _ I.equivFin.symm.injective).eq_zero_of_aeval_eq_zero R this⟩
  refine (degree_le_card_generators y (fun o : Option I => o.elim (y c₀) fun i => y i / y c₀) fun c => ?_).trans (by simpa using a1)
  rw [← div_mul_cancel₀ (y c) h0]
  exact mul_mem (generated_field_le_of_subset (Set.range_subset_iff.2 fun i => subset_field_generated_by_set _ (by exact ⟨some i, rfl⟩)) (mem_generated_field_iff_algebraic.2 (ite_101 c)))
    (subset_field_generated_by_set _ ⟨none, rfl⟩)

theorem independent_germ_family_bound {q : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → L} (h : q.IsPrime) (hq : ∀ G, aeval x G = 0 ↔ G ∈ q) :
    AnalyticFieldExtensions_1.polynomial_ideal_complexity q ≤ total_degree_aeval_le_sq ℂ x := by
  obtain ⟨S, _, g, g1, g2⟩ := AnalyticFieldExtensions_1.Z.AnalyticExtensions.exists_independent_quotient_coordinates q
  have := Fintype.ofFinite S
  rw [← g1, Nat.card_eq_fintype_card]
  refine card_independent_le_degree_bound x g (algebraicIndependent_iff.2 fun G z => g2.eq_zero_of_aeval_eq_zero G ?_)
  have h := comp_aeval_apply X (Ideal.Quotient.mkₐ ℂ q) (rename g G)
  rw [aeval_X_left_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2
    ((hq _).1 ((aeval_rename g x G).trans z)), aeval_rename] at h
  exact h.symm

def BaseChangeCompatibility (θ : A → κ → ℂ) (e : κ ≃ Fin n) (q : Ideal (MvPolynomial (Fin n) ℂ)) (W : Set A) : Prop :=
  ∀ (Q : MvPolynomial κ ℂ) k, Q.IsHomogeneous k → (rename e Q ∈ q ↔ ∀ τ ∈ W, eval (θ τ) Q = 0)
def Hom (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop := ∀ G ∈ q, ∀ k, homogeneousComponent k G ∈ q

theorem con_100 (fx : ThetaLevelHypotheses) (hM : F.ProjectiveImageCriterion Y θ 𝒯) (e : κ ≃ Fin n) {W : Set A} (hW : F.matrix_domain_condition Y (F.exists_valuation_comparison_family θ) W) :
    ∃ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime ∧ Hom q ∧ BaseChangeCompatibility θ e q W := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hM.ne τ (by obtain ⟨T, -, rfl⟩ := hW.1; exact hτ.1))
  obtain ⟨p0, p1, -⟩ := ((fx.siegel_field A κ Y θ 𝒯 hM).2 c₀).1 W hW ⟨τ, hτ, h0⟩
  obtain ⟨B, _, _, z, hz⟩ := AnalyticFieldExtensions_2.R.adic_complete_witt_lift (F.vanishing_of_homogeneous_saturation θ c₀ W)
  have h : ∀ (Q : MvPolynomial (Fin n) ℂ) k, Q.IsHomogeneous k → (aeval (fun i => Polynomial.X *
      Polynomial.C ((z ∘ e.symm) i)) Q = 0 ↔ aeval (z ∘ e.symm) Q = 0) := fun Q k hQ => by
    rw [PolynomialMatrix_4.X.homogeneous_aeval_mul_variable hQ, mul_eq_zero_iff_left (pow_ne_zero _ Polynomial.X_ne_zero), Polynomial.C_eq_zero]
  refine ⟨RingHom.ker (aeval fun i => Polynomial.X * Polynomial.C ((z ∘ e.symm) i)), RingHom.ker_isPrime _,
    fun G g k => (h _ k (homogeneousComponent_isHomogeneous k G)).2 (PolynomialMatrix_4.X.cone_aeval_homogeneous g k), fun Q k hQ =>
      (h _ k hQ.rename_isHomogeneous).trans ?_⟩
  rw [aeval_rename, Function.comp_assoc, e.symm_comp_self, Function.comp_id, hz]
  exact ⟨fun u τ' v => (p1.ge v).2 Q u k hQ, mem_vanishing_ideal_of_homogeneous hQ c₀⟩

def bounded_power_series_subring (θ : A → κ → ℂ) (w : ℕ) (ω : ℝ) (W : Set A) : Prop :=
  ∀ c : Fin (w + 2) → κ, ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ CommonFormallyEtaleHypersurfaceChart Set.univ e P ∧
    ∀ τ ∈ W, eval (θ τ ∘ c) P = 0
def BlockNormalFormConditions (Y : Set A) (θ : A → κ → ℂ) (𝒯 : Finset (Finset κ)) (b : ℕ) : Prop :=
  ∀ c₀, ∃ 𝓔 : Set (MvPolynomial κ ℂ), (∀ f ∈ 𝓔, f.totalDegree ≤ b ∧ f ∈ F.vanishing_of_homogeneous_saturation θ c₀ Y) ∧ ∀ T ∈ 𝒯,
    ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∏ i ∈ T, x i ≠ 0 → ∃ τ ∈ Y, θ τ c₀ ≠ 0 ∧ F.exists_intermediate_field_with_indep_generators θ c₀ τ = x

theorem prime_ideal_extension_step (fx : ThetaLevelHypotheses) (hM : F.ProjectiveImageCriterion Y θ 𝒯) {b d : ℕ} (hE : BlockNormalFormConditions Y θ 𝒯 b) (hb : b + 1 ≤ d) (e : κ ≃ Fin n) {K : Set ℂ}
    {p q₀ : Ideal (MvPolynomial (Fin n) ℂ)} (hp : p.IsPrime) (hd : AnalyticFieldExtensions_2.complex_set_ideal_degree_condition K d p) {W₀ : Set A} {τ : A} (t1 : τ ∈ W₀)
    (t2 : τ ∈ Y) (l : p ≤ q₀) (h0 : BaseChangeCompatibility θ e q₀ W₀) :
    (∃ G ∉ p, G.totalDegree ≤ d ∧ ∀ q, ∀ W ⊆ Y, Hom q → BaseChangeCompatibility θ e q W → p ≤ q → G ∈ q) ∨
      ∃ V, F.matrix_domain_condition Y (F.exists_valuation_comparison_family θ) V ∧ BaseChangeCompatibility θ e p V ∧ bounded_power_series_subring θ (F.dim Y (F.exists_valuation_comparison_family θ) V) d V := by
  classical
  refine or_iff_not_imp_left.2 fun no => ?_
  obtain ⟨B, _, _, x, hx⟩ := AnalyticFieldExtensions_2.R.adic_complete_witt_lift p
  have hy : ∀ Q : MvPolynomial κ ℂ, aeval (x ∘ e) Q = 0 ↔ rename e Q ∈ p := fun Q => by rw [← aeval_rename, hx]
  obtain ⟨c₀, c1⟩ := Function.ne_iff.1 (hM.ne τ t2)
  obtain ⟨T, T1, adjoint_translation_formula⟩ := hM.exists_bounded_eliminant_of_invariant_family τ t2
  obtain ⟨𝓔, e1, e2⟩ := hE c₀
  obtain ⟨V, v1, v2, v3⟩ := exists_chart_for_parameter_fiber fx hM (y := x ∘ e) (c₀ := c₀) (fun u => c1 ((eval_X c₀).symm.trans
      ((h0 _ 1 (isHomogeneous_X ℂ c₀)).1 (l ((hy _).1 ((aeval_X _ _).trans u))) τ t1))) T1
    (fun u => adjoint_translation_formula (by simpa using (h0 _ _ (homogeneous_prod_variables T)).1 (l ((hy _).1 u)) τ t1)) (e2 T T1) fun f hf => (hy _).2
      (by_contra fun u => no ⟨_, u, (totalDegree_rename_le _ _).trans ((homogenization_degree_successor c₀ f).totalDegree_le.trans
        ((Nat.succ_le_succ (e1 f hf).1).trans hb)), fun q W a _ h _ => (h _ _ (homogenization_degree_successor c₀ f)).2
          fun τ' v => eval_zero_of_saturation_mem (e1 f hf).2 τ' (a v)⟩)
  have le_mul_pow_succ_of_div_le := (independent_germ_family_bound hp hx).trans ((AnalyticFieldExtensions_2.R.degree_le_of_mem_generated_field (g := x ∘ e) fun i =>
    subset_field_generated_by_set _ ⟨e.symm i, congrArg x (e.apply_symm_apply i)⟩).trans v2)
  refine ⟨V, v1, fun Q k hQ => (hy Q).symm.trans (v3 Q k hQ), fun c => ?_⟩
  by_cases inj : Function.Injective c
  · have ite_101 := e.injective.comp inj
    obtain ⟨S, s1, s2⟩ := exists_subset_card_eq (s := univ.image (e ∘ c)) (n := AnalyticFieldExtensions_1.polynomial_ideal_complexity p + 1) (by
      rw [card_image_of_injective _ ite_101, card_fin]; omega)
    obtain ⟨G, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, -⟩ := hd S s2
    obtain ⟨P, rfl⟩ := exists_rename_eq_of_vars_subset_range G _ ite_101 fun i hi => by simpa using s1 (level_subgroup_of_matrix_and_polynomial hi)
    obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := PolynomialMatrix_4.X.exists_uniform_section_witness (AddMonoidHom.id _) g2
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := homogeneousComponent_isHomogeneous k P
    have scaled_product_le_scaled_sq := homogeneousComponent_isHomogeneous k (rename (e ∘ c) P)
    have connected_invariant_open_comparison : homogeneousComponent k (rename (e ∘ c) P) ∈ p := by_contra fun u =>
      no ⟨_, u, scaled_product_le_scaled_sq.totalDegree_le.trans (shifted_commutator_sandwich_eq_zero.trans lift_compatibility_of_intertwining), fun q W _ a _ h => a _ (h g1) k⟩
    replace mul_106 : homogeneousComponent k (rename (e ∘ c) P) ≠ 0 := mul_106
    replace shifted_commutator_sandwich_eq_zero : k ≤ (rename (e ∘ c) P).totalDegree := shifted_commutator_sandwich_eq_zero
    rw [← rename_homogeneousComponent] at mul_106
    rw [← rename_homogeneousComponent, ← rename_rename] at connected_invariant_open_comparison
    refine ⟨d, _, le_rfl, fun u => mul_106 (by rw [u, map_zero]), ⟨⟨k, shifted_commutator_sandwich_eq_zero.trans lift_compatibility_of_intertwining, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩, fun _ => trivial⟩, fun τ' v => ?_⟩
    rw [← eval_rename]
    exact (v3 _ k ad_mul_vec_eq_inclusion_mul_ad_mul_projection.rename_isHomogeneous).1 ((hy _).2 connected_invariant_open_comparison) τ' v
  · obtain ⟨i, j, u, ne⟩ := Function.not_injective_iff.1 inj
    exact ⟨d, X i - X j, le_rfl, sub_ne_zero.2 (X_injective.ne ne), ⟨⟨1, by omega,
      (isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)⟩, fun _ => trivial⟩, fun τ' _ => by simp [u]⟩

omit [Fintype κ] in
theorem valuation_subring_le_of_center_le {e : κ ≃ Fin n} {p q : Ideal (MvPolynomial (Fin n) ℂ)} {W : Set A} (h : Hom q) (h1 : BaseChangeCompatibility θ e q W)
    (h2 : BaseChangeCompatibility θ e p W) : q ≤ p := fun G g => by
  rw [← sum_homogeneousComponent G]
  refine sum_mem fun k _ => ?_
  have a := (homogeneousComponent_isHomogeneous k G).rename_isHomogeneous (f := e.symm)
  have b := (h2 _ k a).trans (h1 _ k a).symm
  rw [rename_rename, e.self_comp_symm, rename_id_apply] at b
  exact b.2 (h G g k)

theorem exists_polynomial_relations_of_integral {g M b : ℕ} (hq : ∀ T, T ∈ relation_witness_subsets g M ↔ weighted_degree_sequence_condition.finite_witness_condition T) (h : period_bound_condition_1 g M b) : BlockNormalFormConditions (exi_130 g) (number_field_evaluation_estimate M) (relation_witness_subsets g M) b := by
  intro c₀
  obtain ⟨𝓔, h1, h2, h3⟩ := h c₀
  generalize ex (1 / (8 * M ^ 2)) = ζ at h2 h3
  have dg : ∀ f ∈ 𝓔, f.totalDegree ≤ b := fun f hf =>
    (Finset.sup_mono (support_map_of_injective f (RingHom.injective_int (algebraMap ℤ ℂ))).ge).trans
      (bounded_field_elements_2.total_degree_le_of_growth (P := map (algebraMap ℤ ℂ) f) fun t ρ u v => by rw [eval_map, ← aeval_def]; exact h1 f hf t ρ u v)
  have ev : ∀ (x : FiniteRelationWitnesses g M → ℂ) (f : MvPolynomial (Option (FiniteRelationWitnesses g M)) ℤ), aeval x (aeval (fun o : Option (FiniteRelationWitnesses g M) =>
      (o.elim (C ζ) X : MvPolynomial (FiniteRelationWitnesses g M) ℂ)) f) = aeval (fun o : Option (FiniteRelationWitnesses g M) => o.elim ζ x) f := fun x f =>
    (comp_aeval_apply _ (aeval x : MvPolynomial (FiniteRelationWitnesses g M) ℂ →ₐ[ℂ] ℂ).toRingHom.toIntAlgHom f).trans
      (congrArg (aeval · f) (_root_.funext fun o => by cases o <;> simp))
  refine ⟨aeval (fun o : Option (FiniteRelationWitnesses g M) => (o.elim (C ζ) X : MvPolynomial (FiniteRelationWitnesses g M) ℂ)) '' 𝓔,
    Set.forall_mem_image.2 fun f hf => ⟨le_trans ?_ (dg f hf), ?_⟩, fun T hT x a b =>
      h3 x (fun f hf => (ev x f).symm.trans (a _ ⟨f, hf, rfl⟩)) ⟨T, (hq T).1 hT, prod_ne_zero_iff.1 b⟩⟩
  · conv_lhs => rw [f.as_sum, map_sum]
    refine totalDegree_finsetSum_le fun m hm => le_trans ?_ (le_totalDegree hm)
    rw [aeval_monomial, ← Algebra.smul_def]
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans ?_))
    cases i <;> simp
  · rintro _ ⟨τ, hτ, rfl⟩
    exact (ev _ f).trans (h2 τ hτ.1 hτ.2 f hf)

theorem exists_exponential_counting_parameters {b x : ℕ} {f : ℕ → ℕ} (hb : ContainsSpecialLinear_1 b) (hn : n ≤ b) (f1 : Monotone f) (f2 : ∀ x, x ≤ f x) (hx : b ≤ x) :
    ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] x) ^ (n + 1) ^ 2 ≤ (fun e => E 1 (f e))^[b + 2] x := by
  have m := Function.monotone_iterate_of_id_le (f := fun e => E 1 (f e)) fun e => (f2 e).trans (le_expansion 1 _)
  have h0 : ∀ k, b ≤ f ((fun e => E 1 (f e))^[k] x) := fun k => hx.trans ((m (Nat.zero_le k) x).trans (f2 _))
  have h : ∀ k, (fun e => f e ^ 2 ^ (n + 5))^[k] x ≤ (fun e => E 1 (f e))^[k] x := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact valuation_comparison_of_relations (hb.mono (h0 k)) (Le.mono (j := 5) (Le.pow (Le.measure_singleton_eq_zero (f1 ih)) (Le.pow (j := 1) Le.exists_exponential_counting_parameters
        (Le.add (Le.measure_singleton_eq_zero (hn.trans (h0 k))) Le.exists_exponential_counting_parameters))))
  rw [Function.iterate_succ_apply' _ (b + 1)]
  exact valuation_comparison_of_relations (hb.mono (h0 _)) (Le.mono (j := 5) (Le.pow (Le.measure_singleton_eq_zero ((h _).trans ((m (Nat.succ_le_succ hn) x).trans (f2 _))))
    (Le.pow (j := 1) (Le.add (Le.measure_singleton_eq_zero (hn.trans (h0 _))) Le.exists_exponential_counting_parameters) Le.exists_exponential_counting_parameters)))

theorem trace_sum_mul_of_commute (hq : ∀ g M, 0 < M → ∀ T, T ∈ relation_witness_subsets g M ↔ weighted_degree_sequence_condition.finite_witness_condition T) (fx : ThetaLevelHypotheses) : arithmetic_family_polynomial_lifting := by
  rintro g M b f lv eq hb hm f1 f2 exists_integral_regular_representation δ V ⟨𝒢, g1, hV⟩
  have hM := fx.siegel_finite_family g M _ lv.1
  have hE := exists_polynomial_relations_of_integral (hq g M lv.1.1) eq
  obtain ⟨n, hn, ⟨e⟩⟩ : ∃ n ≤ b, Nonempty (FiniteRelationWitnesses g M ≃ Fin n) :=
    ⟨_, le_trans (by simp [two_mul]) hm, ⟨Fintype.equivFin _⟩⟩
  have u := exists_exponential_counting_parameters hb hn f1 f2 (show b ≤ δ + b + 1 by omega)
  have exi_122 : 65536 ≤ b := hb
  have sY : ∀ W, ideal_rank_relation M V W → W ⊆ exi_130 g := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun W (h : ideal_rank_relation M V W) => con_100 fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f d → 1 ≤ d → (∀ W, ideal_rank_relation M V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f d ∧ (∀ F ∈ Fs, AnalyticFieldExtensions_2.power_series_evaluation_condition ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f d)
        univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | ideal_rank_relation M V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 le_one_sub_inv_mul =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, le_one_sub_inv_mul W h l⟩⟩
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := AnalyticFieldExtensions_2.extension_property_of_polynomial_property (AnalyticFieldExtensions_2.polynomial_condition_of_valuation_bounds AnalyticFieldExtensions_2.number_field_valuation_condition_holds_1 AnalyticFieldExtensions_2.number_field_valuation_condition_proved_1) n (δ + b + 1) ⊤ f
    (q '' {W | ideal_rank_relation M V W}) (by omega) (by omega) f1 f2 (Set.forall_mem_image.2 bracket_quadratic_form_le) fun d p hd hp hR => by
      by_cases ex : ∃ W, ideal_rank_relation M V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, tez_100, twm_100⟩ := ex
      obtain ⟨τ, hτ⟩ := tez_100.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := prime_ideal_extension_step fx hM hE (show b + 1 ≤ d by omega) e hp hR hτ (sY _ tez_100 hτ) twm_100.le
        (eva_104 _ tez_100)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (definable_formula_exists_arrays W h) (eva_104 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, -⟩, ⟨σ, s1, s2⟩, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_integral_regular_representation d V' v1 v3
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k mul_106).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (mul_106.totalDegree_le.trans shifted_commutator_sandwich_eq_zero)) (by omega) fun W h l => (eva_104 W h Θ k mul_106).2 ?_
        have c1 : W ⊆ V' := exists_finite_submodule_presentation v1.1 h.1.1 fun Q k a b => (eva_104 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine mul_vec_eq_zero_of_det_ne_zero W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (valuation_subring_le_of_center_le (definable_formula_exists_arrays W h) (eva_104 W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, mul_106⟩, -⟩ := g1 P a
        exact (v2 P k mul_106).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (mul_106.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (eva_104 W h P k mul_106).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, Sub M W → Sub M W' → BaseChangeCompatibility (number_field_evaluation_estimate M) e r W → BaseChangeCompatibility (number_field_evaluation_estimate M) e r W' → W = W' := fun a b c d =>
    (exists_finite_submodule_presentation b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (exists_finite_submodule_presentation a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | ideal_rank_relation M V W} := fun W h W' h' z => eq h.1 h'.1 (eva_104 W h) (z ▸ eva_104 W' h')
  have mem_subfield_of_algebraic_sequence : δ + b + 1 ≤ (fun e => E 1 (f e))^[b + 2] (δ + b + 1) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f e))
    (fun e => (f2 e).trans (le_expansion 1 _)) (Nat.zero_le (b + 2)) (δ + b + 1)
  generalize (fun e => E 1 (f e))^[b + 2] (δ + b + 1) = ω at u mem_subfield_of_algebraic_sequence ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := prime_ideal_extension_step fx hM hE (show b + 1 ≤ ω by omega) e (bracket_quadratic_form_le W h) (AnalyticFieldExtensions_2.R.ideal_degree_condition_mono
    ((Nat.le_self_pow (by positivity) _).trans u) (matrix_submodule_bound_combined _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (eva_104 W h)
  · exact absurd (a3 _ W (sY W h) (definable_formula_exists_arrays W h) (eva_104 W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (eva_104 W h) v2
    exact v3

end PolynomialMatrix_4.U.arithmetic_family_polynomial_lifting
