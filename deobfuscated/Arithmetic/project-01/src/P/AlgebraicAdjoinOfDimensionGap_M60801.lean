import P.AdditionFormulaDerivatives_M57878
import P.ExistsColumnChoiceForDetProduct_M95497
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace AlgebraicCoordinates_1.auxiliary_coefficient_polynomial
open MvPolynomial IntermediateField E291425 Matrix AlgebraicCoordinates_1.admissible_local_sections
open AlgebraicCoordinates_1.W (exists_map_of_cone_preserving cone_map_up mem_open_of_bijective_reindex eval_map_generated aeval_map_subtype_rename eval_eq_zero_of_aeval_eq_zero_of_indep base_change_of_compatible_maps)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing)
noncomputable section
variable {κ K W : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] [Field K] [IsAlgClosed K] [CharZero K] [Field W]
  [IsAlgClosed W] [CharZero W] [Algebra κ K] [Algebra K W] [Algebra κ W] [IsScalarTower κ K W]
  {f g : DifferentialLieComparison κ 2} {b m : ℕ} {ι : Fin 3 → GeneratedDegreeBound K 1} {q : GeneratedDegreeBound K 2} {t : Fin 2 → W} {x x' : Fin 3 → W}

theorem algebraic_adjoin_of_dimension_gap (h : AlgebraicIndependent κ x) (h' : AlgebraicIndependent κ x') : ∃ τ : W ≃ₐ[κ] W, τ ∘ x = x' :=
  ValuedFieldExtensions_6.D.algebraic_adjoin_of_dimension_gap (by rw [eval_eq_zero_of_mapped_theta_vanishing, eval_eq_zero_of_mapped_theta_vanishing, (RingHom.injective_iff_ker_eq_bot _).1 h, (RingHom.injective_iff_ker_eq_bot _).1 h'])
theorem exists_independent_iterated_preimage (w : coordinate_field_generation) (d2 : 2 ≤ f.d) (h : AlgebraicIndependent κ x) {Q : GeneratedDegreeBound W 2} (m : point_lies_in_open f b Q) (e : eval x Q = 0) :
    ∃ l, 0 < l ∧ (∃ x₀, AlgebraicIndependent κ x₀ ∧ (f.pow l).cont_diff_at_complex_linear_apply x₀ = x) ∧ ∀ x', AlgebraicIndependent κ x' →
      (f.pow l).cont_diff_at_complex_linear_apply x' = x → ∃ θ : W →ₐ[κ] W, Function.Bijective θ ∧ θ ∘ x = x' ∧ exists_map_of_cone_preserving θ Q ∣ up W (f.pow l) Q := by
  obtain ⟨φ, hφ⟩ := algebraic_adjoin_of_dimension_gap (x' := f.cont_diff_at_complex_linear_apply x) h (algebraicIndependent_iff.2 fun A z =>
    (map_eq_zero_iff _ f.pull_injective).1 (h.eq_zero_of_aeval_eq_zero _ ((f.aeval_pull x A).trans z)))
  obtain ⟨l, analytic_at_of_local_condition, hl⟩ := (w κ W f d2 b x h).2 φ (congrFun hφ) φ.bijective
  have a : ∀ l, ⇑((φ : W →ₐ[κ] W) ^ l) ∘ x = (f.pow l).cont_diff_at_complex_linear_apply x := fun l => by
    induction l with
    | zero => exact (f.pow_apply_eq_iterate_1 0 x).symm
    | succ l ih => rw [pow_succ, DifferentialLieComparison.pow_succ_composition, DifferentialLieComparison.composition_apply, ← ih, differential_comparison_map, ← hφ]; rfl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : W ≃ₐ[κ] W, (Φ : W →ₐ[κ] W) = (φ : W →ₐ[κ] W) ^ l :=
    ⟨.ofBijective ((φ : W →ₐ[κ] W) ^ l) (by rw [AlgHom.coe_pow]; exact φ.bijective.iterate l), rfl⟩
  have a := a l
  rw [← hΦ] at a hl
  refine ⟨l, analytic_at_of_local_condition, ⟨(Φ.symm : W →ₐ[κ] W) ∘ x, h.map' Φ.symm.injective,
    by rw [differential_comparison_map, ← a]; exact funext fun i => Φ.symm_apply_apply _⟩, fun x' h' e' => ?_⟩
  obtain ⟨τ, rfl⟩ := algebraic_adjoin_of_dimension_gap h h'
  have r : ⇑((τ.symm.trans Φ.symm : W ≃ₐ[κ] W) : W →ₐ[κ] W) ∘ x = x := funext fun i => Φ.symm_apply_eq.2
    (τ.symm_apply_eq.2 ((congrFun (e'.symm.trans (differential_comparison_map _ (τ : W →ₐ[κ] W) x)) i).trans (congrArg τ (congrFun a i).symm)))
  have := map_dvd (exists_map_of_cone_preserving (τ : W →ₐ[κ] W)) (hl _ (mem_open_of_bijective_reindex (σ := (τ.symm.trans Φ.symm : W ≃ₐ[κ] W))
    (τ.symm.trans Φ.symm).bijective m) (by rw [← r, eval_map_generated, e, map_zero])).1
  rw [cone_map_up, show exists_map_of_cone_preserving (τ : W →ₐ[κ] W) (map ((Φ : W →ₐ[κ] W) : W →+* W) (exists_map_of_cone_preserving ((τ.symm.trans Φ.symm : W ≃ₐ[κ] W) : W →ₐ[κ] W) Q))
    = Q from MvPolynomial.ext _ _ fun α => by simp [coeff_map], MvPolynomial.map_map] at this
  exact ⟨(τ : W →ₐ[κ] W).comp (τ.symm.trans Φ.symm : W ≃ₐ[κ] W), τ.bijective.comp (τ.symm.trans Φ.symm).bijective,
    funext fun i => congrArg τ (congrFun r i), this⟩

variable (κ) in
def E (s : Fin 2 → W) : GeneratedDegreeBound W 1 →ₐ[κ] W := (aeval s).restrictScalars κ
theorem scheme_point_criterion_of_finite_type {A B : Fin 3 → GeneratedDegreeBound W 1} (h : ∀ s, E κ s ∘ A = E κ s ∘ B) : A = B :=
  funext fun i => MvPolynomial.funext fun s => congrFun (h s) i
theorem aeval_comp_eval_eq (A : Fin 2 → GeneratedDegreeBound W 1) (s : Fin 2 → W) : (E κ s ∘ fun i => aeval A (ι i)) = field_range_le_of_ratios_generate ι fun k => eval s (A k) :=
  funext fun i => comp_aeval_apply A ((aeval s).restrictScalars K) (ι i)
theorem exists_domain_pair (I : integral_form_condition) (B : ratio_multiplier_intermediate_valuation_condition) (d2 : 2 ≤ f.d) (p : IntegralFieldRealization m ι q) (w : TupleClosureAxioms f b ι) (ht : AlgebraicIndependent K t) :
    ∃ n, padic_matrix_polynomial_condition (W := W) (field_range_le_of_ratios_generate ι) (f.pow n).exists_section_derivative_matrix := by
  obtain ⟨n, ζ, h_loc_16452, h⟩ := exists_iterate_with_root_symmetry (W := W) d2 w 0 one_pos (J := field_range_le_of_ratios_generate ι) fun s => by rw [pow_one, DifferentialLieComparison.pow_apply_eq_iterate_1]; rfl
  obtain ⟨Δ, h_ne_zero_33, hΔ⟩ := inj (W := W) I B p
  have U : ∀ z s : Fin 2 → W, (E κ s ∘ fun i => aeval (fun k => (C (z k) * X k : GeneratedDegreeBound W 1)) (ι i)) = field_range_le_of_ratios_generate ι (z * s) :=
    fun z s => (aeval_comp_eval_eq _ s).trans (congrArg _ (funext fun k => by simp))
  refine ⟨n, fun s i z => ?_⟩
  rw [← one_mul s, ← U]
  refine exists_column_choice_for_det_product _ _ ((U 1 s).trans (.trans (congrArg _ (funext fun k => ?_)) (U (Pi.mulSingle i ζ) s).symm))
    (scheme_point_criterion_of_finite_type (κ := κ) fun s => by rw [← differential_comparison_map, ← differential_comparison_map, U, U, h, one_mul]) fun c => h_loc_16452 ?_
  · rcases eq_or_ne k i with rfl | c
    exacts [by simp [z], by simp [c]]
  · have := hΔ t (Pi.mulSingle i ζ * t) (mt (ht.eq_zero_of_aeval_eq_zero _) h_ne_zero_33) (by rw [← U, ← c, U, one_mul])
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, mul_assoc, mul_comm (t 1),
      mul_left_inj' (mul_ne_zero (ht.ne_zero 0) (ht.ne_zero 1))] at this
    revert this
    exact (Fin.forall_fin_two (p := fun i => (Pi.mulSingle i ζ : Fin 2 → W) 0 = (Pi.mulSingle i ζ : Fin 2 → W) 1 → ζ = 1)).2
      ⟨by simp, by simp [eq_comm]⟩ i
theorem prime_specialization_of_uniformizer (I : integral_form_condition) (B : ratio_multiplier_intermediate_valuation_condition) (exists_diagonalizing_matrix : coordinate_field_generation) (d2 : 2 ≤ f.d) (p : IntegralFieldRealization m ι q) (w : TupleClosureAxioms f b ι)
    (gen : ∀ G : GeneratedDegreeBound κ 2, q ∣ map (algebraMap κ K) G → G = 0) (ht : AlgebraicIndependent K t) :
    ∃ (l : ℕ) (Z : Finset (GeneratedDegreeBound κ 2)), 0 < l ∧ Z.Nonempty ∧ (∀ G ∈ Z, CommonFormallyEtaleHypersurfaceChart G ∧ padic_matrix_polynomial_condition (W := W) (field_range_le_of_ratios_generate ι) G) ∧
      ∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).cont_diff_at_complex_linear_apply y) G = 0 := by
  have hx : AlgebraicIndependent κ (field_range_le_of_ratios_generate ι t) := algebraicIndependent_iff.2 fun H z => by
    obtain ⟨Z, a, c⟩ := filtered_piece_le_homogeneous_image (κ := κ) (con_100 (W := K) (S := Set.univ) p fun _ _ _ => trivial)
    have := ht.eq_zero_of_aeval_eq_zero _ ((comp_aeval_apply ι ((aeval t).restrictScalars κ) H).trans z)
    refine MvPolynomial.funext fun y => (c y (fun G u => ((a G u).1.1 (gen G (((B K m ι q p).1 _ (base_change_of_compatible_maps _ (a G u).1).1).1
      (MvPolynomial.funext fun s => ?_)))).elim) H ?_).trans (map_zero _).symm
    · exact (aeval_bind₁ s _ _).trans ((aeval_map_algebraMap K _ _).trans
        (((a G u).2 _ ⟨s, trivial, rfl⟩).trans (map_zero _).symm))
    · rintro _ ⟨s, -, rfl⟩
      exact (comp_aeval_apply ι (E κ s) H).symm.trans (by rw [this, map_zero])
  have P0 := (B K m ι q p).2.2.2.1 W
  obtain ⟨l, analytic_at_of_local_condition, ⟨x₀, h0, e0⟩, hl⟩ := exists_independent_iterated_preimage (b := b) exists_diagonalizing_matrix d2 hx ⟨P0.prime, (gram_form_eq_quadratic_of_sum P0).1, fun n => by
    obtain ⟨_, ι', q', e, a, p', -, k⟩ := w n
    have := gram_form_eq_quadratic_of_sum ((B K _ _ _ p').2.2.2.1 W)
    exact ⟨_, this.1, this.2.trans_le a, ((B W _ _ _ P0).1 _ ((eval_eq_zero_of_aeval_eq_zero_of_indep W (f.pow n)).singular_etale_pull_degree this.1).1).1
      (MvPolynomial.funext fun s => (aeval_bind₁ s _ _).trans ((congrArg (eval · _) (ratio_generator_comp ι s)).trans
        ((aeval_map_subtype_rename _ _ _).trans (by rw [ev k, on p', map_zero]))))⟩⟩ (on p t)
  obtain ⟨_, ι', q', e, -, p', a, k⟩ := w l
  have e1 : 0 < e := Nat.pos_of_mul_pos_right ((pow_pos f.d_pos l).trans_le a)
  obtain ⟨u, hu⟩ := coordinate_derivative_of_simple_root e1 t
  have eventually_residue_span_bound := fun x' a c => (hl x' a c).elim fun θ d => d.2.1 ▸ addition_formula_derivatives I B d2 p w p' l e1 (ev k) ht hu θ d.1 d.2.2 (d.2.1 ▸ c)
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := filtered_piece_le_homogeneous_image (κ := κ) (con_100 (W := W) (S := {s | ∃ i, s i = 0}) p fun c s a =>
    a.imp fun i z => by rw [Pi.smul_apply, z, smul_zero])
  have vS : ∀ H : GeneratedDegreeBound κ 2, (∀ y ∈ field_range_le_of_ratios_generate ι '' {s : Fin 2 → W | ∃ i, s i = 0}, aeval y H = 0) ↔ padic_matrix_polynomial_condition (W := W) (field_range_le_of_ratios_generate ι) H := fun H =>
    Set.forall_mem_image.trans ⟨fun h s i z => h ⟨i, z⟩, fun h s z => z.elim (h s)⟩
  simp only [vS] at map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  obtain ⟨n, hn⟩ := exists_domain_pair I B d2 p w ht
  refine ⟨l, Z, analytic_at_of_local_condition, Finset.nonempty_iff_ne_empty.2 fun z => (f.pow n).section_derivative_matrix_ne_zero (MvPolynomial.funext fun y =>
    (determinant_product_equations_of_fintype y (by simp [z]) _ hn).trans (map_zero _).symm), map_zeta_ratio_inv_action, fun y => ⟨fun h G a => ?_, fun h G a => ?_⟩⟩
  · obtain ⟨j, derivation_coordinate_eq_sum, -, tensor_valuation_bound⟩ := eventually_residue_span_bound x₀ h0 e0
    exact ((f.pow l).aeval_pull y G).symm.trans (determinant_product_equations_of_fintype y h _ ((tensor_valuation_bound _).1 fun s i z => by
      rw [DifferentialLieComparison.aeval_pull, derivation_coordinate_eq_sum]; exact (map_zeta_ratio_inv_action G a).2 _ i (by rw [Pi.pow_apply, z, zero_pow e1.ne'])))
  have ξ : ∀ s : Fin 2 → W, (E κ s ∘ fun i => aeval (fun k => (X k ^ e : GeneratedDegreeBound W 1)) (ι i)) = field_range_le_of_ratios_generate ι (s ^ e) :=
    fun s => (aeval_comp_eval_eq _ s).trans (congrArg _ (funext fun k => by simp))
  refine adjoin_generator_comparison (f.pow l) (E κ u) _ h0 (e0.trans (hu ▸ ξ u).symm) (E κ '' {s | ∃ i, s i = 0}) G (fun x' c c' => ?_) y
    fun G' c => determinant_product_equations_of_fintype _ h G' fun s i z => ?_
  · obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := eventually_residue_span_bound x' c (c'.trans (hu ▸ ξ u))
    exact ⟨j, scheme_point_criterion_of_finite_type (κ := κ) fun s => (differential_comparison_map _ _ _).symm.trans ((derivation_coordinate_eq_sum s).trans (ξ s).symm), deriv_eq_sub_base_value, Set.forall_mem_image.2 fun s z =>
      (comp_aeval_apply _ _ _).trans (z.elim ((tensor_valuation_bound G).2 (map_zeta_ratio_inv_action G a).2 s))⟩
  · obtain ⟨r, rfl⟩ := coordinate_derivative_of_simple_root e1 s
    rw [← ξ]
    exact (comp_aeval_apply _ _ _).symm.trans (c _ ⟨r, ⟨i, eq_zero_of_pow_eq_zero z⟩, rfl⟩)

theorem pow (I : integral_form_condition) : valuation_of_analytic_continuation_2 := fun _ B exists_diagonalizing_matrix _ κ K _ _ _ _ _ _ f d2 _ _ b m ι q φ G => by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap κ K).injective
  obtain ⟨W, _, _, _, t, ht⟩ : ∃ (W : Type) (_ : Field W) (_ : IsAlgClosed W) (_ : Algebra K W) (t : Fin 2 → W),
      AlgebraicIndependent K t := ⟨AlgebraicClosure (FractionRing (GeneratedDegreeBound K 1)), _, inferInstance, inferInstance, _,
    (algebraicIndependent_X _ K).map' (f := IsScalarTower.toAlgHom K (GeneratedDegreeBound K 1) _) 
      ((algebraMap (FractionRing (GeneratedDegreeBound K 1)) _).injective.comp (IsFractionRing.injective (GeneratedDegreeBound K 1) _))⟩
  haveI : CharZero W := charZero_of_injective_algebraMap (algebraMap K W).injective
  letI := ((algebraMap K W).comp (algebraMap κ K)).toAlgebra
  haveI : IsScalarTower κ K W := .of_algebraMap_eq fun _ => rfl
  by_contra h
  obtain ⟨M, ι₀, M0, p, e, w⟩ := exists_invertible_matrix_of_composition G.differential_span_of_derivation_stability (not_exists.1 h)
  obtain ⟨l, Z, analytic_at_of_local_condition, z0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := prime_specialization_of_uniformizer I B exists_diagonalizing_matrix d2 p w G.gen ht
  have v : ∀ A ∈ Z, ∀ (s : Fin 2 → K) i, s i = 0 → aeval (field_range_le_of_ratios_generate (ι 0) (M *ᵥ s)) A = 0 := fun A a s i z => by
    rw [← e, ← map_eq_zero (algebraMap K W), ← aeval_algebraMap_apply]
    exact (congrArg (aeval · A) (funext fun r => (aeval_algebraMap_apply W s (ι₀ r)).symm)).trans
      ((map_zeta_ratio_inv_action A a).2 _ i ((congrArg _ z).trans (map_zero _)))
  obtain ⟨c, hc⟩ := G.one l Z analytic_at_of_local_condition z0 (fun A a => (map_zeta_ratio_inv_action A a).1) determinant_product_equations_of_fintype (M *ᵥ ![1, 0]) (M *ᵥ ![0, 1])
    (fun z => one_ne_zero (congrFun (eq_zero_of_mulVec_eq_zero M0 z) 0)) fun A a => ⟨v A a _ 1 rfl, v A a _ 0 rfl⟩
  rw [← mulVec_smul, ← sub_eq_zero, ← mulVec_sub] at hc
  simpa using congrFun (eq_zero_of_mulVec_eq_zero M0 hc) 1

end
end AlgebraicCoordinates_1.auxiliary_coefficient_polynomial
