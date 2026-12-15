import P.ExistsValuationAdaptedCoordinates_M04946
import P.ExistsResidueSpecialization_M35742

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.differential_field_condition_11
open Matrix finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField Filter Topology
open valuation_matrix_subring (BoundedMatrixComparison rational_matrix_algebra_extension_condition OrderedFamilyIso PeriodGrowthBounds PeriodIsogenyData matrix_relation_combine cocharacter_continuation_condition analytic_differential_condition_17)
theorem matrix_condition_of_injective_map {A A' B F : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing F] {N n : ℕ} {P : BoundedMatrixComparison A N n} {P' : BoundedMatrixComparison A' N n}
    {φ : A →+* B} {φ' : A' →+* B} (ψ : B →+* F) (i : Function.Injective ψ) {d d'} {c : transform_compatible N B} (u : IsUnit c)
    (e : ∀ k b, ψ (d k b) = d' k (ψ b)) (h : P.DifferentialLieComparison (ψ.comp φ) P' (ψ.comp φ') d' (c.map ψ)) : P.DifferentialLieComparison φ P' φ' d c := by
  have ad : ∀ x, (P'.ad φ' x).map ψ = P'.ad (ψ.comp φ') (ψ ∘ x) := fun x => map_sum_smul_matrix ψ x fun i => (P'.c i).map φ'
  refine ⟨fun k => ⟨fun a => i ((e _ _).trans ((h.ext k).1 a)), fun a => i ((e _ _).trans (((h.ext k).2 a).trans (by simp [e])))⟩,
    ⟨u, fun x => Matrix.map_injective i ?_⟩, i.comp_left ?_, fun k => Matrix.map_injective i ?_, Matrix.map_injective i ?_⟩ <;>
    beta_reduce
  · rw [Matrix.map_mul, Matrix.map_mul, ad, map_matrix_mul_vec_1, ← h.lie.2]
    exact congrArg _ (map_sum_smul_matrix ψ x fun i => (P.c i).map φ)
  · rw [map_matrix_mul_vec_1, ad, show ψ ∘ (_ - _) = ψ ∘ _ - ψ ∘ _ from funext fun _ => map_sub ψ _ _, map_matrix_mul_vec_1]
    exact h.adjoint_sub_eq_smul_imaginary_unit
  · rw [Matrix.map_add _ (map_add ψ), Matrix.map_mul, Matrix.map_mul, BoundedMatrixComparison.estimate_of_single_depth_weight, map_sum_smul_matrix,
      show (c.map (d k)).map ψ = (c.map ψ).map (d' k) from Matrix.ext fun _ _ => e _ _]
    simp only [e]
    exact h.flat k
  · rw [Matrix.map_mul, Matrix.map_mul]
    exact h.jac.trans (congrArg (· * _) (Matrix.ext fun _ _ => (e _ _).symm))

theorem exists_level_compatible_map (de : coordinate_ratio_analyticity_and_matrix_ode) (specialize_integer_variables : specialization_differential_valuation) (cl : modular_matrix_condition_9) (co : cocharacter_continuation_condition) (local_congruence_of_intertwining : analytic_differential_condition_17) : valuation_product_condition_3 := by
  intro D C s K W l H N A p _ v V M R _ δ a ι h M' R' _ δ' b ι' h_loc_230 h'
  refine ⟨((cl p _ _ _ Fact.out δ'.transfer_invariant_valuation_predicate).2 _ ι' h'.cp).2.2.2.2.1 _ _ a.tendsto_of_completion_fixed, fun η e => ?_⟩
  have e' : ∀ r, η (ι' r) = ι (h_loc_230 r) := DFunLike.congr_fun e
  obtain ⟨d', a', b'⟩ := exists_valuation_adapted_coordinates δ' de co A
  have c' : ∀ d, PeriodGrowthBounds (W.P δ'.j) ((ι.comp h_loc_230).comp δ'.φ) (δ'.g.map (ι.comp h_loc_230)) d (∑ j, d (η (b.t j)) • fun c => η (b.A j c)) :=
    fun d => (b'.cn _ _ _).2 (Finset.sum_congr rfl fun j _ => by simp only [(h'.t j).1, (b'.is_unit_of_invertible_change h' j).1, Function.comp_def, e']; rfl)
  have ex : ∀ x : a.R →+* v.V, (x.comp η).comp ι' = (x.comp ι).comp h_loc_230 := fun x => congrArg x.comp e
  refine ⟨fun α ⟨⟨d, k⟩, m1, dot_product_singleton_words⟩ => ?_, fun ⟨j, g, q⟩ w => ?_⟩
  · choose m0 m1 using m1
    let φ' : W.S δ'.j →+* δ.S := ((W.π α : W.F →+* W.F).comp (W.S δ'.j).subtype).codRestrict δ.S fun x => m0 ⟨x, δ'.mul_mem_both.le x.2⟩
    have f : (ι.comp h_loc_230).comp δ'.φ = (ι.comp δ.lam).comp φ' := RingHom.ext fun x => congrArg ι (m1 ⟨x, δ'.mul_mem_both.le x.2⟩)
    obtain ⟨⟨d₁, u₁⟩, k₁⟩ := de _ _ _ (ModularDivisibilityData.exists_unique_adic_variable_lift specialize_integer_variables A δ).2.2
    obtain ⟨r1, r2⟩ := A.hk δ.j δ'.j d α k
    let c : transform_compatible s.N δ.S := of fun x y => ⟨_, (dot_product_singleton_words x y).2⟩
    have u : IsUnit c := .of_mul_eq_one (of fun x y => ⟨_, (dot_product_singleton_words x y).1⟩) (Matrix.map_injective δ.S.subtype_injective
      (Matrix.map_mul.trans ((mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 r1.lie.1)).trans (map_one δ.S.subtype.mapMatrix).symm)))
    have g := integral_extension_map_1 ι δ.iso.1
    have g' := integral_extension_map_1 (ι.comp h_loc_230) δ'.iso.1
    rw [f] at g' c'
    have gi := (isUnit_iff_isUnit_det _).1 g.1
    obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := local_congruence_of_intertwining s _ _ _ _ _ _ _ φ' d₁ c (ι.comp δ.lam) _ _ (period_isogeny_map_1 (ι.comp δ.φ) (A.exists_unique_adic_variable_lift δ.j).2.2.1)
      (matrix_condition_of_injective_map δ.S.subtype δ.S.subtype_injective u (fun i x => (((k₁ d₁ u₁).2 _ _ _ (signed_level_set_estimate δ.S.subtype (W.d δ.j i)) x).trans (by
        have : ∀ j, W.d δ.j i ((W.P δ.j).t j).1 = if i = j then 1 else 0 := fun j => by
          rw [← (A.exists_unique_adic_variable_lift δ.j).2.2.2.1, ((A.exists_unique_adic_variable_lift δ.j).2.1.dt i j).1, apply_ite Subtype.val]; rfl
        simp [this])).symm) r1) g g'
    refine ⟨((g'.1.mul (u.map (ι.comp δ.lam).mapMatrix)).mul (isUnit_nonsing_inv_iff.2 g.1)).unit,
      fun i => matrix_criterion_of_valuation_reduction _ _ _ (h.t i).2 (c' _) ((k₁ d₁ u₁).2 _ _ _ (signed_level_set_estimate (ι.comp δ.lam) (a.d i))), def_101, ist_100, fun x y E n => ?_⟩
    obtain ⟨t, rfl⟩ := (h.on x y E).1 n
    have t' : δ'.EtaleSolution ((x.comp η).comp ι') (trdeg_of_independent_coordinate_polynomials α y) := fun z => (A.pull d α k y t.pow_mul_mem_of_span_mul_le _ _).1
      ((congrArg (fun r => W.IntegralMatrixHypotheses y (W.π α z) (x r)) ((e' _).trans (congrArg ι (m1 z)))).mpr (t ⟨_, m0 z⟩))
    obtain ⟨c₀, s1, s2⟩ := r2 y t.pow_mul_mem_of_span_mul_le (δ.mul_mem_both.le.trans t.le) (δ'.mul_mem_both.le.trans t'.le)
    refine ⟨_, _, n, (h'.on _ _ _).2 ⟨t', rfl⟩, ?_⟩
    rw [Nat.cast_one, one_smul, Matrix.mul_assoc, s2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ex,
      show c₀ = (c.map (ι.comp δ.lam)).map (valuation_nat_eq_one_of_comap_eq v x) from Matrix.ext fun i j => (s1 i j).lift_unique_of_jacobian (t (c i j))]
    have := congrArg (·.map (valuation_nat_eq_one_of_comap_eq v x)) (nonsing_inv_mul_cancel_right _ (δ'.g.map (ι.comp h_loc_230) * c.map (ι.comp δ.lam)) gi)
    beta_reduce at this
    rw [Matrix.map_mul, Matrix.map_mul (L := δ'.g.map (ι.comp h_loc_230))] at this
    exact congrArg (· * W.E δ.j y) this.symm
  · obtain ⟨j', S', h_loc_15511, h_arg_9222, h_loc_24045, g', h_loc_20146, general_type_adjoin_iff, exists_specialization_aeval_ne_zero⟩ := δ'
    obtain rfl : j' = δ.j := j
    have t : ∀ i, η (b.t i) = a.t i := fun i => by rw [(h'.t i).1, (h.t i).1, e', q]
    have k : ∀ i, a.A i = ∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c) := fun i =>
      ((co s _ _ _ _ (A.exists_unique_adic_variable_lift δ.j).2.1 (period_isogeny_map_1 (ι.comp δ.φ) (A.exists_unique_adic_variable_lift δ.j).2.2.1) _ (integral_extension_map_1 ι δ.iso.1)).1 _ (h.t i).2.1).unique (h.t i).2 (by
        rw [← g, show ι.comp (δ.lam.comp _) = (ι.comp h_loc_230).comp (h_loc_24045.comp (Subring.inclusion h_loc_15511.le)) from
          RingHom.ext fun x => congrArg ι (q x).symm]
        exact c' (a.d i))
    refine ⟨fun i => ⟨t i, fun c => by rw [k i]; simp only [t, a.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]⟩, fun i => ?_, fun c c' z => one_apply_ne fun y => (y ▸ z).false,
      fun x => by simp, fun x y E n => ⟨E, E, n, ?_, by rw [transform_single_one]; simp [Matrix.map_one]⟩⟩
    · rw [← k, Units.val_one, one_mul, mul_one, add_eq_right]
      ext x y
      simp [one_apply, apply_ite (a.d i)]
    · obtain ⟨t, rfl⟩ := (h.on x y E).1 n
      rw [trace_one_ne_zero_of_finite_extension, h'.on, ex]
      exact ⟨w _ _ t, congrArg (fun g => Matrix.map g _ * _) g.symm⟩

end finite_scale_index.extended_lie_algebra.differential_field_condition_11
