import P.ReductionAndAtlasHypotheses_M18148
import P.SumVanishesIffOnUniquenessSets_M57484
import P.FiniteFieldOfAnalyticPolynomial_M75913
import P.HomogeneousSystemOfIntegralExtension_M28195
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces_1
namespace ProjectiveVarieties_1
open ValuedFieldTower_4 IntegralValuation_1

theorem IntegralValuation_1.exists_quartic_duplication_matrix (o : ReductionAndAtlasHypotheses) {N n d a b : ℕ} {A K J : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [Fintype J]
    (G : J → is_polynomial_map N A) (fa : polynomial_family_bounds n d a b (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap A K) G)) (sp : polynomial_direction_condition_1 (gen (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap A K) G))) : ∃ w ≠ (0 : A),
      ∀ (L : Type) [Field L] (φ : A →+* L) (O : ValuationSubring L) (z : L), φ w ≠ 0 → (∀ c, φ c ∈ O) → z ∈ O →
        SquareCornerBounds n a b O (φ w * z) (exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G))) := by
  have inj := IsFractionRing.injective A K
  have hG : ∀ j, (G j).IsHomogeneous d := fun j => IsHomogeneous.of_map inj (fa.1 j)
  have map_polynomial_family_comp : ∀ (B C : Type) [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C), eval_eq_zero_of_aeval_eq_zero_of_indep g (eval_eq_zero_of_aeval_eq_zero_of_indep f G) = eval_eq_zero_of_aeval_eq_zero_of_indep (g.comp f) G :=
    fun B C _ _ f g => funext fun j => map_map f g (G j)
  have on : ∀ (L k : Type) [Field L] [Field k] (φ : A →+* L) (χ : L →+* k) (x : Fin N → k),
      power_series_evaluation_condition (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) χ x ↔ x ≠ 0 ∧ ∀ j, eval₂ (χ.comp φ) x (G j) = 0 := fun L k _ _ φ χ x =>
    ((o.gen N L J (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)).1 k χ x).1.trans (and_congr_right' (forall_congr' fun j => (eval₂_map φ x χ (G j)).congr_left))
  obtain ⟨T, f, t⟩ := o.finite_field_of_ideal_conditions N n d a b K J _ fa
  obtain ⟨u, u0, A', _, j, e, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := exists_column_choice_for_det_product A T f
  have period_pairing_sequence : e.comp j = algebraMap A K := RingHom.ext spe_100
  obtain ⟨-, -, eval_product_coeff_relation, γ, can⟩ := t A' e (eval_eq_zero_of_aeval_eq_zero_of_indep j G) e1 e2 (by rw [map_polynomial_family_comp, period_pairing_sequence])
  obtain ⟨v, v0, γ₀, hγ⟩ := den e1 spe_100 fun q : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ q.1 q.2
  have matrix_factor_eq_of_mul_eq : Function.Injective j := fun x y h => inj (by rw [← spe_100, ← spe_100, h])
  have ho : ∀ q, (γ₀ q).IsHomogeneous (eval_product_coeff_relation + a * (n + 1) + b) := fun q => IsHomogeneous.of_map matrix_factor_eq_of_mul_eq (by
    rw [hγ]
    exact (can.1 _ _).C_mul _)
  have cn : ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 → φ v ≠ 0 → ExponentialIntegrabilityBounds n a b eval_product_coeff_relation (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) fun l S => map φ (γ₀ (l, S)) := by
    intro L _ φ hu wed_100
    obtain ⟨ψ, hψ⟩ := finite_prime_condition_of_max_valuation_diff L φ hu.isUnit
    obtain rfl : φ = ψ.comp j := RingHom.ext fun c => (hψ c).symm
    have c1 := ((o.sat N A' (gen (eval_eq_zero_of_aeval_eq_zero_of_indep j G))).2.2.2.2.2.2 L ψ).2.2.1 n a b eval_product_coeff_relation γ can
    rw [← ((o.gen N A' J (eval_eq_zero_of_aeval_eq_zero_of_indep j G)).2.2.2 L ψ).1, map_polynomial_family_comp] at c1
    refine ⟨fun l S => (ho _).map _, fun k _ χ x x0 hx => ?_⟩
    obtain ⟨w, c, li, s, c0, hc⟩ := c1.2 k χ x x0 hx
    refine ⟨w, χ (ψ (j v)) * c, li, s, mul_ne_zero ((map_ne_zero χ).2 wed_100) c0, fun l S => ?_⟩
    have h : eval₂ χ x (map ψ (γ l S)) = _ := hc l S
    show eval₂ χ x (map (ψ.comp j) (γ₀ (l, S))) = _
    rw [← map_map, hγ, map_mul, map_C, eval₂_mul, eval₂_C, h]
    ring
  obtain ⟨u₁, e₁, u1, h1⟩ := o.common_zero_eq_zero N A (J ⊕ Fin N × (Fin a → Fin (n + 1) → Fin N)) K (Sum.elim G γ₀)
    (Sum.elim (fun _ => d) fun _ => eval_product_coeff_relation + a * (n + 1) + b) (algebraMap A K) (Sum.forall.2 ⟨hG, ho⟩) fun k _ ψ x hx => by
      have z := ((o.gen N A _ (Sum.elim G γ₀)).1 k _ x).1.1 hx
      have finset_condition_4 := (on K k _ ψ x).2 ⟨z.1, fun j => z.2 (.inl j)⟩
      have submodule_size_bound := cn K _ ((map_ne_zero_iff _ inj).2 u0) ((map_ne_zero_iff _ inj).2 v0)
      obtain ⟨w, c, li, s, -, -⟩ := submodule_size_bound.2 k ψ x finset_condition_4.1 finset_condition_4.2
      obtain ⟨l, S, h⟩ := ((o.finite_field_condition_9 N n a b eval_product_coeff_relation K J _ _ fa.2.1 ((((o.gen N K J _).1 k ψ x).2 finset_condition_4).2 n w ⟨li, s⟩).1 submodule_size_bound.1).1 submodule_size_bound k ψ x finset_condition_4).1
      exact h ((eval₂_map _ x ψ _).trans (z.2 (.inr (l, S))))
  have st := IsScalarTower.algebraMap_eq A K (AlgebraicClosure K)
  have : Algebra.IsAlgebraic A (AlgebraicClosure K) := ⟨fun y => (IsFractionRing.isAlgebraic_iff A K _).2 (Algebra.IsAlgebraic.isAlgebraic y)⟩
  have ite_101 : Function.Injective (algebraMap A (AlgebraicClosure K)) := by
    rw [st]
    exact (algebraMap K (AlgebraicClosure K)).injective.comp inj
  obtain ⟨t, t0, ht⟩ := homogeneous_system_of_integral_extension (Ω := AlgebraicClosure K) (fun k _ _ φ => IntegralExtensionMaps.ext (fun x y h => ite_101 (congrArg Subtype.val h)) φ) hG
    fun l h => sp _ (algebraMap K _) l fun x hx => h x fun j => by
      rw [aeval_def, st]
      exact ((on K _ _ _ x).1 hx).2 j
  refine ⟨u * v * u₁ * t, mul_ne_zero (mul_ne_zero (mul_ne_zero u0 v0) fun h => u1 (by rw [h, map_zero])) t0, fun L _ φ O z h0 hφ hz => ?_⟩
  have h_loc_23187 := h0
  simp only [map_mul, mul_ne_zero_iff] at h_loc_23187
  have uniform_bound_self_adjoint_integral_matrix := fun (k : Type) [Field k] (χ : L →+* k) x => ((o.sat N L (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G))).2.2.2.1 k χ x).1.trans (on L k φ χ x)
  refine ⟨⟨eval_product_coeff_relation, _, ((o.sat N L _).2.2.2.2.2.1 n a b eval_product_coeff_relation _).2 (cn L φ h_loc_23187.1.1.1 h_loc_23187.1.1.2), fun l S α => (coeff_map φ _ α).symm ▸ hφ _,
    fun L' _ χ O' x cm hx summand_witt_lift ⟨i, hermitian_pairing_eq_twice_norm_sq⟩ => ?_⟩, fun l _ li => ?_⟩
  · subst cm
    by_contra! h
    have le : O'.valuation (χ (φ (u * v * u₁ * t) * z)) ≤ O'.valuation (χ.comp φ u₁) :=
      valuation_aeval_le_pow O' (z := χ (φ (u * v * t) * z)) (by simp only [map_mul, RingHom.comp_apply]; ring) (mul_mem (hφ (u * v * t)) hz :)
    have tendsto_inv_pow_at_top_zero : 0 < O'.valuation (χ.comp φ u₁) := zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero χ).2 h_loc_23187.1.2))
    have := small (f := χ.comp φ) (O := O') hφ summand_witt_lift (G := Sum.elim G γ₀) tendsto_inv_pow_at_top_zero (Sum.forall.2 ⟨fun j => by
      rw [Sum.elim_inl, ((uniform_bound_self_adjoint_integral_matrix L' χ x).1 hx).2 j, map_zero]
      exact tendsto_inv_pow_at_top_zero, fun q => by
      rw [Sum.elim_inr, ← eval₂_map]
      exact (h q.1 q.2).trans_le le⟩) (h1 i)
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow, hermitian_pairing_eq_twice_norm_sq, one_pow, mul_one] at this
    exact lt_irrefl _ this
  · obtain ⟨L', _, χ, O', x, rfl, x0, hx, summand_witt_lift, le⟩ := ht L φ O l h_loc_23187.2 hφ li
    exact ⟨L', inferInstance, χ, O', x, rfl, (uniform_bound_self_adjoint_integral_matrix L' χ x).2 ⟨x0, hx⟩, summand_witt_lift, (valuation_aeval_le_pow O' (z := χ (φ (u * v * u₁) * z))
      (by simp only [map_mul]; ring) (mul_mem (hφ (u * v * u₁)) hz :)).trans le⟩

theorem number_field_valuation_of_reduction_1 : ReductionAndAtlasHypotheses → infinite_absolute_value_condition := by
  intro o s N n d a b r
  obtain ⟨c, hc⟩ := o.exists_finite_prime_witnesses (relation_monomials s N d) (fun c L _ _ y => ∀ H : ℝ, Module.finrank ℚ L ≤ r → 1 ≤ H → cone_transform_condition n d a b (sum_relation_monomials y) → (∀ α, arithmetic_point_condition H (y α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, SquareCornerBounds n a b O (D : L) (eval_eq_zero_of_mapped_theta_vanishing d (sum_relation_monomials y)))
    (fun c c' l L _ _ y h H h1 h2 h3 h4 => (h H h1 h2 h3 h4).imp fun D p => ⟨p.1, p.2.1.trans (mono h2 l l), p.2.2⟩) fun K _ _ x hx => by
      obtain ⟨A₀, _, _, _, _, _, π, exists_injective_matrix_extension, p1, p2⟩ := exists_valuation_adapted_coordinates x hx
      have ne : ∀ P, π P ≠ 0 → aeval x (map (algebraMap ℤ ℚ) P) ≠ 0 := fun P h => by
        rw [aeval_map_algebraMap, ← p1]
        exact (map_ne_zero_iff _ (IsFractionRing.injective A₀ K)).2 h
      have rel : ∀ (L : Type) [Field L] [NumberField L] (y : relation_monomials s N d → L), (∀ P : MvPolynomial (relation_monomials s N d) ℚ, aeval x P = 0 → aeval y P = 0) →
          ∀ P : MvPolynomial (relation_monomials s N d) ℤ, aeval x P = 0 → aeval y P = 0 := fun L _ _ y h P e =>
        (aeval_map_algebraMap ℚ y P).symm.trans (h _ ((aeval_map_algebraMap ℚ x P).trans e))
      have x0 : ∀ i, algebraMap A₀ K (π (X i)) = x i := fun i => (p1 _).trans (aeval_X _ _)
      by_cases g : cone_transform_condition n d a b (sum_relation_monomials x)
      swap
      · obtain ⟨u, u0, hu⟩ := o.field_ring_condition_4 s N n d a b A₀ K (sum_relation_monomials fun i : relation_monomials s N d => π (X i)) ((o.matrix_action_on_polynomial s N A₀ 0).2.2.2.2.1 d _).1
        obtain ⟨P, rfl⟩ := exists_injective_matrix_extension u
        refine ⟨_, 0, ne P u0, fun L _ _ y h1 h2 H _ _ h3 _ => (g ?_).elim⟩
        obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
        rw [aeval_map_algebraMap, ← hφ] at h2
        rw [← matrix_coordinate_polynomial_of_nondegenerate φ (fun i => π (X i)) y fun i => (hφ _).trans (aeval_X _ _)] at h3
        rw [← matrix_coordinate_polynomial_of_nondegenerate _ _ x x0]
        exact hu L φ h2 h3
      have integral_matrix_hypotheses_of_growth := g.nice
      rw [← sum_vanishes_iff_on_uniqueness_sets o.exists_ratio_generators (algebraMap A₀ K) (fun i => π (X i)) x x0] at integral_matrix_hypotheses_of_growth
      obtain ⟨w, wei_121, hw⟩ := exists_quartic_duplication_matrix o _ integral_matrix_hypotheses_of_growth.1 integral_matrix_hypotheses_of_growth.2.1
      obtain ⟨P, rfl⟩ := exists_injective_matrix_extension w
      obtain ⟨c, hc⟩ := norm_sq_mul_pow_le_sum_of_squares P
      obtain ⟨c', hc'⟩ := exists_exponential_counting_parameters c r
      refine ⟨_, c', ne P wei_121, fun L _ _ y h1 h2 H hr hH _ h4 => ?_⟩
      rw [aeval_map_algebraMap] at h2
      obtain ⟨B, vector_submodule_of_matrix, differential_field_condition_11, block_matrix_data⟩ := hc' H hH
      have hB : ∀ ι : L →+* ℂ, ‖ι (aeval y P)‖ ≤ B := fun ι => by
        rw [linear_differential_operator_identity]; exact (hc _ H hH fun i => (h4 i).2 ι).trans differential_field_condition_11
      obtain ⟨D, padic_field_derivation, ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, D1⟩ := SmoothHypersurfaces_1.AdjointGeneratingTriple.isi_100 hr (int (fun i => (h4 i).1) P) h2 vector_submodule_of_matrix hB
      obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
      refine ⟨D, padic_field_derivation, ((D1 ι).trans (mul_le_mul_of_nonneg_right (hB ι) (pow_nonneg (zero_le_one.trans vector_submodule_of_matrix) r))).trans block_matrix_data, fun O => ?_⟩
      have mem : ∀ w : L, IsIntegral ℤ w → w ∈ O := fun w h =>
        (o.height_one_condition_4.1 L 1 w one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact h⟩ O (by rw [Nat.cast_one, map_one])
      obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
      have := hw L φ O z ((hφ P).trans_ne h2) (exists_injective_matrix_extension.forall.2 fun Q => by
        rw [hφ]
        exact mem _ (int (fun i => (h4 i).1) Q)) (mem z map_zeta_ratio_inv_action)
      rw [sum_vanishes_iff_on_uniqueness_sets o.exists_ratio_generators φ _ y fun i => (hφ _).trans (aeval_X _ _), hφ, ← determinant_product_equations_of_fintype] at this
      exact this
  refine ⟨c, fun L _ _ F H h1 h2 h3 h4 => ?_⟩
  have e := ((o.matrix_action_on_polynomial s N L F).2.2.2.1 d h3.multiadditive_extension).2.2.2
  have := hc L (fun α : relation_monomials s N d => F.coeff α.1) H h1 h2 (by rwa [e]) fun α => h4 α.1
  rwa [e] at this

end ProjectiveVarieties_1
