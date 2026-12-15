import P.RadicalModuleHypotheses_M20782
import P.ExistsAlgClosedValuationExtension_M78241
set_option autoImplicit false

noncomputable section
open MvPolynomial IsLocalRing Matrix

namespace ProjectiveVarieties_1.prime_measure_bound_condition_1
variable {N n d a b e : ℕ} {A k E : Type} [CommRing A] [Field k] [Field E] {I I' : Ideal (is_polynomial_map N A)} {γ : map_111 N n a A} {g : Matrix (Fin N) (Fin N) A}

theorem val {B C : Type} [CommRing B] [CommRing C] {f : A →+* B} (j : B →+* C) {x : Fin N → B} {w : Fin (n + 1) → Fin N → B} {c : B}
    (h : Val e γ f x w c) : Val e γ (j.comp f) (fun i => j (x i)) (fun i l => j (w i l)) (j c) := fun l S => by
  rw [← hom_eval₂, h l S, map_mul, map_mul, map_pow, map_prod]
  exact congrArg _ (Finset.prod_congr rfl fun t _ => j.map_det _)

theorem on {ψ : A →+* k} (j : k →+* E) {z : Fin N → k} (h : power_series_evaluation_condition I (j.comp ψ) fun i => j (z i)) : power_series_evaluation_condition I ψ z :=
  ⟨fun u => h.1 (funext fun i => by rw [u]; exact map_zero j), fun f m => (map_eq_zero j).1 ((hom_eval₂ _ _ _ _).trans (h.2 f m))⟩

theorem exists_product_coeff_of_bounded_degree {ψ : A →+* k} (j : k →+* E) {z t : Fin N → k} (h : t ∈ tangent_1 I ψ z) : (fun i => j (t i)) ∈ tangent_1 I (j.comp ψ) fun i => j (z i) := fun f m => by
  have := congrArg j (h f m)
  rw [map_sum, map_zero] at this
  exact (Finset.sum_congr rfl fun i _ => by rw [map_mul, hom_eval₂]).trans this

section
variable [Algebra k E] [PerfectField k] (exists_subst_hom_preserving_constant : analytic_polynomial_condition_14) (aev_100 : ideal_bound_condition_2) (dom : binary_polynomial_value_condition_1) {ρ : A →+* k} (hρ : Function.Surjective ρ)
  (can : ExponentialIntegrabilityBounds n a b e I γ) (mod : IntegralProjectiveFamily n d a b I') {ψ : A →+* E} (hψ : (algebraMap k E).comp ρ = ψ) {x : Fin N → E}
  (o : power_series_evaluation_condition I ψ x) (o' : power_series_evaluation_condition I' ψ (g.map ψ *ᵥ x)) (weighted_polynomial_degree : ∀ t ∈ tangent_1 I ψ x, g.map ψ *ᵥ t = 0 → t = 0)
  (hP : ∀ f, eval₂ ψ x f = 0 → ∃ h, eval₂ ψ x h ≠ 0 ∧ h * f ∈ I ⊔ (RingHom.ker ρ).map C)
include exists_subst_hom_preserving_constant aev_100 dom hρ can mod hψ o o' weighted_polynomial_degree hP

theorem adjoin_image_eq_top_of_base_change (sum_vanishes_iff_on_uniqueness_sets : IntermediateField.adjoin k (Set.range x) = ⊤) : ρ g.det ≠ 0 := by
  obtain ⟨u, c, li, sp, -⟩ := can.2 E ψ x o.1 o.2
  have ev : ∀ (z : Fin N → E) q, aeval z (MvPolynomial.map ρ q) = eval₂ ψ z q := fun z q => by rw [aeval_def, eval₂_map, hψ]
  have ex : ∀ i, ∃ D : Derivation k E E, ∀ l, D (x l) = u i l := fun i => aev_100 N k E x (u i) sum_vanishes_iff_on_uniqueness_sets fun f hf => by
    obtain ⟨f, rfl⟩ := map_surjective ρ hρ f
    rw [ev] at hf
    obtain ⟨h, h0, m⟩ := hP f hf
    obtain ⟨p, differential_lie_comparison_reindex, q, map_mod_principal, s⟩ := Submodule.mem_sup.1 m
    have q0 : MvPolynomial.map ρ q = 0 := (MvPolynomial.ker_map ρ).ge map_mod_principal
    have s' : MvPolynomial.map ρ p = MvPolynomial.map ρ h * MvPolynomial.map ρ f := by rw [← map_mul, ← s, map_add, q0, add_zero]
    have t : ∀ j, eval₂ ψ x (pderiv j p) = eval₂ ψ x h * aeval x (pderiv j (MvPolynomial.map ρ f)) := fun j => by
      rw [← ev, ← pderiv_map, s', pderiv_mul, map_add, map_mul, map_mul, ev x f, hf, mul_zero, zero_add, ev]
    have z : ∑ j, eval₂ ψ x (pderiv j p) * u i j = 0 := sp.subset (Submodule.subset_span ⟨i, rfl⟩) p differential_lie_comparison_reindex
    simp only [t, mul_assoc, ← Finset.mul_sum] at z
    exact (mul_eq_zero.1 z).resolve_left h0
  choose D hD using ex
  obtain ⟨P, pp, hP', lin⟩ := mod.integral k ρ
  obtain rfl : P = exists_nsmul_mem_lattice_span (I'.map (MvPolynomial.map ρ)) := Ideal.ext hP'
  obtain ⟨e', γ', matrix_mul_left_cancel_of_injective⟩ := mod.canonical
  have S := exists_subst_hom_preserving_constant N k (I'.map (MvPolynomial.map ρ))
  have S' := (exists_subst_hom_preserving_constant N A I').2.2.2.2.2.2 k ρ
  have c2 := (S.2.2.2.2.2.1 n a b e' _).2 (S'.2.2.1 n a b e' γ' matrix_mul_left_cancel_of_injective)
  have ist_100 := (S.2.2.2.1 E (algebraMap k E) _).1.2 ((S'.2.1 E (algebraMap k E) (g.map ψ *ᵥ x)).1.2 (by rw [hψ]; exact o'))
  have hψ' : ∀ r, ψ r = algebraMap k E (ρ r) := fun r => by rw [← hψ]; rfl
  have derivation_y_eq : (fun i j => D i ((g.map ψ *ᵥ x) j)) = (g.map ψ).mulVecLin ∘ u := funext fun i => funext fun j => by
    show D i (∑ l, ψ (g j l) * x l) = ∑ l, ψ (g j l) * u i l
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [hψ', ← Algebra.smul_def, ← Algebra.smul_def, Derivation.map_smul, hD]
  intro z
  rw [RingHom.map_det] at z
  obtain ⟨v, v0, wed_100⟩ := exists_vecMul_eq_zero_iff.2 z
  have m := dom N n k E _ (g.map ψ *ᵥ x) D pp (fun K _ φ y h => (c2.2 K φ y h.1 h.2).imp fun w ⟨_, h⟩ => ⟨h.1, h.2.1⟩) ist_100.2
    (derivation_y_eq ▸ li.map (Submodule.disjoint_def.2 fun t m z => weighted_polynomial_degree t (sp.subset m) z)) (∑ i, C (v i) * X i) (by
      have : (algebraMap k E ∘ v) ᵥ* g.map ψ = 0 := funext fun j => by
        have := (algebraMap k E).map_vecMul (ρ.mapMatrix g) v j
        rw [wed_100, Pi.zero_apply, map_zero] at this
        rw [← hψ]
        exact this.symm
      simp only [map_sum, map_mul, aeval_C, aeval_X]
      exact (dotProduct_mulVec (algebraMap k E ∘ v) _ x).trans (by rw [this, zero_dotProduct]))
  have analytic_at_of_local_condition := lin _ m (IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _)
  exact v0 (funext fun i => by simpa [Pi.single_apply] using congrArg (MvPolynomial.eval (Pi.single i 1)) analytic_at_of_local_condition)

theorem map_aeval_eq_zero_of_ker_le : ρ g.det ≠ 0 := by
  obtain ⟨F, _, _, j, z, hj, rfl, sum_vanishes_iff_on_uniqueness_sets⟩ := top (k := k) x
  obtain rfl : j.comp ((algebraMap k F).comp ρ) = ψ := by rw [← hψ, ← hj, RingHom.comp_assoc]
  refine adjoin_image_eq_top_of_base_change exists_subst_hom_preserving_constant aev_100 dom hρ can mod rfl (on j o) (on j (by rw [aeval_preserves_congruence]; exact o')) (fun t m u => ?_) (fun f u => ?_) sum_vanishes_iff_on_uniqueness_sets
  · have := weighted_polynomial_degree _ (exists_product_coeff_of_bounded_degree j m) (by
      rw [← aeval_preserves_congruence, u]
      exact funext fun _ => map_zero _)
    exact funext fun i => (map_eq_zero j).1 (congrFun this i)
  · obtain ⟨h, h0, m⟩ := hP f (by rw [← hom_eval₂, u, map_zero])
    exact ⟨h, fun w => h0 (by rw [← hom_eval₂, w, map_zero]), m⟩

end

theorem prime_specialization_of_uniformizer (exists_subst_hom_preserving_constant : analytic_polynomial_condition_14) (vb : nonzero_val_witness_condition) (aev_100 : ideal_bound_condition_2) (dom : binary_polynomial_value_condition_1) (tendsto_coeff_sum_smul : integral_tangent_generators_exist) {e' : ℕ} {L F : Type} [Field L] [Field F]
    {O : ValuationSubring L} [PerfectField (ResidueField O)] {V : ValuationSubring F} {I I' P : Ideal (is_polynomial_map N O)} {γ γ' : map_111 N n a O}
    {g : Matrix (Fin N) (Fin N) O} {c₀ : O} (can : ExponentialIntegrabilityBounds n a b e I γ) (matrix_mul_left_cancel_of_injective : ExponentialIntegrabilityBounds n a b e' I' γ')
    (rel : ideal_pair_compatibility e e' I I' γ γ' O.subtype (g.map O.subtype) c₀) (π : is_polynomial_map N O →+* V) (h_loc_21154 : ∀ q ∈ I, π q = 0) (fl : ∀ u, π (C u) = 0 → u = 0)
    (h_loc_14093 : ∀ q, IsUnit (π q) ↔ q ∉ P) (ad_commutes_with_local_operators : (maximalIdeal O).map C ≤ P) {i₀ : Fin N} (residue_polynomial_1 : ∑ i, C (g i₀ i) * X i ∉ P)
    (red : ∀ f ∈ P, ∃ h ∉ P, h * f ∈ I ⊔ (maximalIdeal O).map C) : IsUnit c₀ ∧ (0 < a → IntegralProjectiveFamily n d a b I' → IsUnit g.det) := by
  obtain ⟨f, hf⟩ : ∃ f : O →+* V, f = π.comp C := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin N → V, x = fun i => π (X i) := ⟨_, rfl⟩
  have ev : ∀ q, eval₂ f x q = π q := fun q => by rw [hf, hx]; exact (map_mvPolynomial_eq_eval₂ π q).symm
  have definable_polynomial_system : ∀ u, f u = π (C u) := fun u => by rw [hf]; rfl
  have loc : IsLocalHom f := ⟨fun r u => by_contra fun w => (h_loc_14093 _).1 (definable_polynomial_system r ▸ u) (ad_commutes_with_local_operators (Ideal.mem_map_of_mem _ w))⟩
  have group_action_of_lie_data : Function.Injective (V.subtype.comp f) :=
    V.subtype_injective.comp ((injective_iff_map_eq_zero f).2 fun u z => fl u (definable_polynomial_system u ▸ z))
  obtain ⟨φ, hφ⟩ : ∃ φ : L →+* F, φ.comp O.subtype = V.subtype.comp f :=
    ⟨IsFractionRing.lift group_action_of_lie_data, RingHom.ext fun r => IsFractionRing.lift_algebraMap group_action_of_lie_data r⟩
  have uy : IsUnit ((g.map f *ᵥ x) i₀) := by
    have := (h_loc_14093 _).2 residue_polynomial_1
    rw [← ev, eval₂_sum] at this
    simp only [eval₂_mul, eval₂_C, eval₂_X] at this
    exact this
  have mem_of_differential_valuation : ∃ i, IsUnit (x i) := (exists_of_isUnit_sum (s := Finset.univ) (f := fun i => f (g i₀ i) * x i) uy).imp fun i h => isUnit_of_mul_isUnit_right h.2
  have level_coordinate_comparison : ∀ q ∈ I, eval₂ f x q = 0 := fun q m => (ev q).trans (h_loc_21154 q m)
  have h_loc_12329 : ∀ {K : Type} [Field K] (j : V →+* K) {J : Ideal (is_polynomial_map N O)} {z : Fin N → V}, (∃ i, IsUnit (z i)) → (∀ q ∈ J, eval₂ f z q = 0) →
      power_series_evaluation_condition J (j.comp f) fun i => j (z i) := fun j J z ⟨i, u⟩ h =>
    ⟨fun w => (u.map j).ne_zero (congrFun w i), fun q m => by rw [← hom_eval₂, h q m, map_zero]⟩
  obtain ⟨w, c, v1, f1, f2, -⟩ := tendsto_coeff_sum_smul N n a b e O F V f I γ x can mem_of_differential_valuation level_coordinate_comparison
  have R := rel F φ (fun i => V.subtype (x i)) fun i j => V.subtype (w i j)
  have exists_congruent_lift_of_small_coordinates : (g.map O.subtype).map φ = g.map (V.subtype.comp f) := by
    rw [← hφ]
    rfl
  rw [hφ, exists_congruent_lift_of_small_coordinates] at R
  simp only [← aeval_preserves_congruence f V.subtype g] at R
  obtain ⟨r1, r2, add_le_mul_add_div⟩ := R (h_loc_12329 V.subtype mem_of_differential_valuation level_coordinate_comparison) f1
  have valuation_bound_of_total_degree : ∀ q ∈ I', eval₂ f (g.map f *ᵥ x) q = 0 := fun q m =>
    V.subtype_injective ((hom_eval₂ q f V.subtype _).trans ((r1.2 q m).trans (map_zero V.subtype).symm))
  obtain ⟨w', c', v2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, la⟩ := tendsto_coeff_sum_smul N n a b e' O F V f I' γ' _ matrix_mul_left_cancel_of_injective ⟨i₀, uy⟩ valuation_bound_of_total_degree
  choose M hM using fun i => la (g.map f *ᵥ w i) (r2.2.subset (Submodule.subset_span ⟨i, rfl⟩))
  have hj : ∀ {K : Type} [Field K] (j : V →+* K) i, (fun l => j ((g.map f *ᵥ w i) l)) = ∑ s, (j.mapMatrix (Matrix.of M)) i s • fun l => j (w' s l) :=
    fun j i => funext fun l => by
      rw [hM, Finset.sum_apply, Finset.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun s _ => map_mul j _ _
  have B := vb N n a e' O F γ' (V.subtype.comp f) (fun i => V.subtype ((g.map f *ᵥ x) i)) fun i l => V.subtype (w' i l)
  have v3 := add_le_mul_add_div _ (val V.subtype v1)
  rw [(funext (hj V.subtype) : (fun i l => V.subtype ((g.map f *ᵥ w i) l)) = _)] at v3
  have q := B.2.1 r1.1 map_ring_bifiltration_exp_mul_exp.1 _ _ ((B.1 _ _).1 v3) (val V.subtype v2)
  rw [show φ c₀ = V.subtype (f c₀) from RingHom.congr_fun hφ c₀, ← RingHom.map_det, ← map_pow, ← map_mul, ← map_mul] at q
  have un : IsUnit (f c₀ * c * (Matrix.of M).det ^ a) := V.subtype_injective q ▸ c'.isUnit
  refine ⟨(isUnit_map_iff f _).1 (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left un)), fun a0 mod => ?_⟩
  have matrix_directional_derivative := ((isUnit_pow_iff a0.ne').1 (isUnit_of_mul_isUnit_right un)).map (residue V)
  rw [RingHom.map_det] at matrix_directional_derivative
  letI := (ResidueField.map f).toAlgebra
  have is_analytic_over_of_involution_preserving : ∀ q, eval₂ ((residue V).comp f) (fun i => residue V (x i)) q ≠ 0 ↔ q ∉ P := fun q => by
    rw [← hom_eval₂, ev, residue_ne_zero_iff_isUnit, h_loc_14093]
  refine (residue_ne_zero_iff_isUnit _).1 (map_aeval_eq_zero_of_ker_le exists_subst_hom_preserving_constant aev_100 dom residue_surjective can mod (ResidueField.map_comp_residue f) (h_loc_12329 (residue V) mem_of_differential_valuation level_coordinate_comparison)
    (by rw [← aeval_preserves_congruence f (residue V) g x]; exact h_loc_12329 (residue V) ⟨i₀, uy⟩ valuation_bound_of_total_degree) (fun t m => inj lie_bracket_matrix_intertwine.1 matrix_directional_derivative.ne_zero (fun i => ?_) t (f2.2.superset m)) fun p z => ?_)
  · exact (aeval_preserves_congruence f (residue V) g (w i)).symm.trans (hj (residue V) i)
  · obtain ⟨h, h0, m⟩ := red p (by_contra fun w => (is_analytic_over_of_involution_preserving p).2 w z)
    exact ⟨h, (is_analytic_over_of_involution_preserving h).2 h0, by rw [ker_residue]; exact m⟩

end ProjectiveVarieties_1.prime_measure_bound_condition_1

namespace ProjectiveVarieties_1

theorem ideal_valuation_of_binary_conditions : RadicalIdealCriteria → nonzero_val_witness_condition → ideal_bound_condition_2 → binary_polynomial_value_condition_1 → integral_tangent_generators_exist → valuation_bound_and_det_unit_condition := by
  intro K vb aev_100 dom tendsto_coeff_sum_smul N n d a b e e' L _ O _ I I' γ γ' g c₀ can matrix_mul_left_cancel_of_injective exists_polynomial_mobius_transform ⟨i₀, j₀, un⟩ rel
  obtain ⟨Q, P, h_loc_3339, coordinate_components_invariant_1, h_loc_15708, complex_growth_condition, fl, ad_commutes_with_local_operators, residue_polynomial_1, red⟩ := exists_polynomial_mobius_transform (g i₀) ⟨j₀, un⟩
  obtain ⟨V, π, h_loc_21154, h_loc_14093⟩ := prime_measure_bound_condition_1.exists_alg_closed_valuation_extension complex_growth_condition
  have h := fun m : O.valuation c₀ ≤ 1 => prime_measure_bound_condition_1.prime_specialization_of_uniformizer (d := d) (c₀ := ⟨c₀, (O.valuation_le_one_iff _).1 m⟩) K.sat vb aev_100 dom tendsto_coeff_sum_smul can matrix_mul_left_cancel_of_injective rel π
    (fun q u => (h_loc_21154 q).2 (h_loc_15708 u)) (fun u z => fl u ((h_loc_21154 _).1 z)) h_loc_14093 ad_commutes_with_local_operators residue_polynomial_1 red
  exact ⟨le_of_not_gt fun l => l.ne ((O.valuation_eq_one_iff _).1 (h l.le).1), fun a0 v => (h v.le).2 a0⟩

end ProjectiveVarieties_1
