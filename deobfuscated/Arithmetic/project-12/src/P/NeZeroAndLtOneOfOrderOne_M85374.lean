import P.DerivEqSumOfWeightedSum_M42387
import P.InvariantSiegelFamily_M87010

noncomputable section
namespace w_arith.ValueGroupArithmetic.ValuationNorm
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.ValueGroupArithmetic w_arith.ValueGroupArithmetic.eval_optional_coordinate w_arith.ValueGroupArithmetic.satisfies_lie_constraints w_arith.ValueGroupArithmetic.MatrixValuation_4

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem ne_zero_and_lt_one_of_order_one {u : Valuation F Γ} (hu : Place_1 K u) {c : K} (hc : c ≠ 0) : u (ι c) = 1 :=
  weierstrass_derivation_substitution ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc)) one_ne_zero (by rw [hu.1, multiplier_one])
    (by rw [hu.2, order_one_of_is_big_o])

theorem log_base_max_one (S : DirectionalValuationData 2 K F D) {t : F} (ht : t ≠ 0) : eta_100 (max 1 (S.wei_121 t)) = max 0 (eta_100 (S.wei_121 t)) := by
  have first_factor_relation_of_product : S.wei_121 t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  rcases le_total (S.wei_121 t) 1 with h | h
  · rw [max_eq_left h, multiplier_one, max_eq_left (real_coordinate_nonpos first_factor_relation_of_product h)]
  · have := bounded_integral_lie_matrix_realization.ratio_multiplier_mono one_ne_zero first_factor_relation_of_product h
    rw [multiplier_one] at this
    rw [max_eq_right h, max_eq_right this]

theorem order_max_one_base_zero (S : DirectionalValuationData 2 K F D) (t : F) : sum_109 (max 1 (S.wei_121 t)) = 0 := by
  rcases le_total (S.wei_121 t) 1 with h | h
  · rw [max_eq_left h, order_one_of_is_big_o]
  · rw [max_eq_right h, S.sum_compl_eq_zero_1]

theorem base_value_le_max_pow (S : DirectionalValuationData 2 K F D) {g t : F} (k : ℕ) (hg : g ≠ 0) (ht : t ≠ 0) (h : exists_scaled_comparison_maps S g t k ≤ 0) :
    S.wei_121 g ≤ max 1 (S.wei_121 t) ^ k := by
  have adjoin_image_eq_top_of_base_change : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have FiniteEvaluationScheme : max 1 (S.wei_121 t) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  unfold exists_scaled_comparison_maps at h
  have l : eta_100 (S.wei_121 g) ≤ eta_100 (max 1 (S.wei_121 t) ^ k) := by rw [matrix_bounds_of_pow FiniteEvaluationScheme, log_base_max_one S ht]; linarith
  refine (weight_le_of_valuation_le adjoin_image_eq_top_of_base_change (pow_ne_zero _ FiniteEvaluationScheme)).2 ?_
  rcases l.lt_or_eq with l | l
  · exact Or.inl l
  · exact Or.inr ⟨l, by rw [sum_compl_coordinates_pow FiniteEvaluationScheme, order_max_one_base_zero, mul_zero, S.sum_compl_eq_zero_1]⟩

section small_parameter_norm_estimate
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {valuation_monomial_lt_comparison : (F → F) → Set F}
variable {a : Fin 4 → F} {la : K}

theorem div_algebra_map_mem {R : Subalgebra K F} {x : F} (hx : x ∈ R) (c : K) : x / ι c ∈ R := by
  rw [div_eq_mul_inv, ← map_inv₀]; exact R.mul_mem hx (R.algebraMap_mem _)

theorem small_parameter_norm_estimate (C : Complex 2 K F D base valuation_monomial_lt_comparison) (core : Core C) (hN : ∀ x, LocalBasisConditions K (C.S x).wei_121)
    (hs : ResidueDerivationData D a la) (h2 : ‖(2 : K)‖ = 1 / 2) {μ : ℝ} (hμ : arithmetic_function_family_of_intertwining (1 / 4) ≤ μ) {κ π : K}
    (hκ : ‖2 * κ‖ * μ ^ 2 < ‖π‖) (hπ : π ≠ 0) {frame_residual mixed_anticommutator_eq_scaled_delta : F} (hy0 : frame_residual ∈ IsFiniteOrbitCover K (a 1) 3)
    (hy1 : mixed_anticommutator_eq_scaled_delta ∈ IsFiniteOrbitCover K (a 1) 3) (h1 : (1 : F) ∈ base) (hab : ∀ i, a i ∈ base)
    (hpb : ∀ i j, exists_coordinate_slice_degree_lt_three D a la i j ∈ base) (hyb : frame_residual ∈ base ∧ mixed_anticommutator_eq_scaled_delta ∈ base)
    (hT : ∀ δ, a 1 ∈ valuation_monomial_lt_comparison δ ∧ (a 1)⁻¹ ∈ valuation_monomial_lt_comparison δ ∧ ι (8 * κ / π) ∈ valuation_monomial_lt_comparison δ ∧ (∀ i, a i ∈ valuation_monomial_lt_comparison δ) ∧
      (∀ i j, exists_coordinate_slice_degree_lt_three D a la i j ∈ valuation_monomial_lt_comparison δ) ∧ (ι κ * EquivariantDomainFamily.m768693 D δ a 3 / ι la - frame_residual) / ι π ∈ valuation_monomial_lt_comparison δ ∧
      (-(ι κ * EquivariantDomainFamily.m768693 D δ a 1) / (a 1 * ι la) - mixed_anticommutator_eq_scaled_delta) / ι π ∈ valuation_monomial_lt_comparison δ) :
    ∃ θ < 0, bounded_integral_lie_matrix_realization.Inv_100 C (fun δ => (ι κ * EquivariantDomainFamily.m768693 D δ a 3 / ι la - frame_residual) / ι π) (a 1) 3 θ ∧
      bounded_integral_lie_matrix_realization.Inv_100 C (fun δ => (-(ι κ * EquivariantDomainFamily.m768693 D δ a 1) / (a 1 * ι la) - mixed_anticommutator_eq_scaled_delta) / ι π) (a 1) 3 θ := by
  have n := hs.exists_local_modular_solution.ne
  have exc_101 := n 1
  have hla : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  have hpi : ι π ≠ 0 := (map_ne_zero _).2 hπ
  have hD : D (a 1) ≠ 0 := fun h => hs.exists_local_modular_solution.mat_109 1 3 (by decide) (by
    rw [exi_101, hs.one, h, Derivation.map_one_eq_zero]; ring)
  have bounded_aeval_int : ∀ z i, (C.S z).wei_121 (a i) ≤ max 1 ((C.S z).wei_121 (a 1)) := fun z i => by
    have := derivation_height_gap_bound C core hN 1 (n i) hD h1 ⟨hab i, hab 1⟩
      (fun δ => ⟨(hT δ).2.2.2.1 i, (hT δ).1, (hT δ).2.1⟩) (coordinate_mem_of_residue_derivation hs i)
      (fun x hx => real_coordinate_nonpos ((Valuation.ne_zero_iff _).2 (n i)) (residue_coordinate_le_one (C.S x) hx hs i)) z
    simpa using base_value_le_max_pow (C.S z) 1 (n i) exc_101 this
  have bp : ∀ z i j, (C.S z).wei_121 (exists_coordinate_slice_degree_lt_three D a la i j) ≤ max 1 ((C.S z).wei_121 (a 1)) ^ 2 := fun z i j => by
    by_cases hij : i = j
    · subst hij
      rw [show exists_coordinate_slice_degree_lt_three D a la i i = 0 by simp [exists_coordinate_slice_degree_lt_three, exi_101]]; rw [Valuation.map_zero]; exact zero_le'
    have p0 : exists_coordinate_slice_degree_lt_three D a la i j ≠ 0 := div_ne_zero (hs.exists_local_modular_solution.mat_109 j i (Ne.symm hij)) hla
    have := derivation_height_gap_bound C core hN 2 p0 hD h1 ⟨hpb i j, hab 1⟩
      (fun δ => ⟨(hT δ).2.2.2.2.1 i j, (hT δ).1, (hT δ).2.1⟩) (quadratic_slice_mem_orbit_cover hs i j)
      (fun x hx => real_coordinate_nonpos ((Valuation.ne_zero_iff _).2 p0) (by
        have := (hs.le i j).2 _ hx 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this)) z
    exact base_value_le_max_pow (C.S z) 2 p0 exc_101 this
  have h_loc_692 : ∀ u : Valuation F Γ, Place_1 K u → u (ι κ) ≤ 1 := fun u hu => by
    have := IsFiniteOrbitCover.c (K := K) (t := a 1) κ u hu; rwa [pow_zero] at this
  have h_loc_12317 : ∀ δ, (fun δ => (ι κ * EquivariantDomainFamily.m768693 D δ a 3 / ι la - frame_residual) / ι π) δ ∈ valuation_monomial_lt_comparison δ ∧ a 1 ∈ valuation_monomial_lt_comparison δ ∧
      (a 1)⁻¹ ∈ valuation_monomial_lt_comparison δ := fun δ => ⟨(hT δ).2.2.2.2.2.1, (hT δ).1, (hT δ).2.1⟩
  have h_loc_5971 : ∀ δ, (fun δ => (-(ι κ * EquivariantDomainFamily.m768693 D δ a 1) / (a 1 * ι la) - mixed_anticommutator_eq_scaled_delta) / ι π) δ ∈ valuation_monomial_lt_comparison δ ∧ a 1 ∈ valuation_monomial_lt_comparison δ ∧
      (a 1)⁻¹ ∈ valuation_monomial_lt_comparison δ := fun δ => ⟨(hT δ).2.2.2.2.2.2, (hT δ).1, (hT δ).2.1⟩
  have h_loc_13051 : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) →
      (fun δ => (ι κ * EquivariantDomainFamily.m768693 D δ a 3 / ι la - frame_residual) / ι π) δ ∈ R := fun R hR δ h_lt_341 => by
    have hm := derivation_data_mem_subring R δ h_lt_341 (fun i => hR _ (hab i)) 3
    exact div_algebra_map_mem (R.sub_mem (div_algebra_map_mem (R.mul_mem (R.algebraMap_mem κ) hm.1) la) (hR _ hyb.1).1) π
  have h_loc_8628 : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) →
      (fun δ => (-(ι κ * EquivariantDomainFamily.m768693 D δ a 1) / (a 1 * ι la) - mixed_anticommutator_eq_scaled_delta) / ι π) δ ∈ R := fun R hR δ h_lt_341 => by
    have hm := derivation_data_mem_subring R δ h_lt_341 (fun i => hR _ (hab i)) 1
    show (-(ι κ * EquivariantDomainFamily.m768693 D δ a 1) / (a 1 * ι la) - mixed_anticommutator_eq_scaled_delta) / ι π ∈ R
    rw [show -(ι κ * EquivariantDomainFamily.m768693 D δ a 1) / (a 1 * ι la) = -(ι κ * EquivariantDomainFamily.m768693 D δ a 1) * (a 1)⁻¹ / ι la by ring]
    exact div_algebra_map_mem (R.sub_mem (div_algebra_map_mem (R.mul_mem (R.neg_mem (R.mul_mem (R.algebraMap_mem κ) hm.1))
      (hR _ (hab 1)).2) la) (hR _ hyb.2).1) π
  have h_loc_11393 : ∀ (δ : F → F) (u : Valuation F Γ), Place_1 K u → (∀ x, u (δ x) ≤ u x) →
      u ((fun δ => (ι κ * EquivariantDomainFamily.m768693 D δ a 3 / ι la - frame_residual) / ι π) δ) ≤ max 1 (u (a 1)) ^ 3 := fun δ u hu hδ => by
    obtain ⟨projection_eq_of_bracket_eq_zero, -⟩ := normalized_derivation_bound hs δ u hu hδ
    show u ((ι κ * EquivariantDomainFamily.m768693 D δ a 3 / ι la - frame_residual) / ι π) ≤ _
    rw [map_div₀, ne_zero_and_lt_one_of_order_one hu hπ, div_one]
    refine (u.map_sub _ _).trans (max_le ?_ (hy0 u hu))
    rw [map_div₀, ne_zero_and_lt_one_of_order_one hu hs.ne, div_one, u.map_mul]
    calc u (ι κ) * u (EquivariantDomainFamily.m768693 D δ a 3) ≤ 1 * (u (ι la) * max 1 (u (a 1)) ^ 3) := mul_le_mul' (h_loc_692 u hu) projection_eq_of_bracket_eq_zero
      _ = max 1 (u (a 1)) ^ 3 := by rw [ne_zero_and_lt_one_of_order_one hu hs.ne, one_mul, one_mul]
  have h_loc_1024 : ∀ (δ : F → F) (u : Valuation F Γ), Place_1 K u → (∀ x, u (δ x) ≤ u x) →
      u ((fun δ => (-(ι κ * EquivariantDomainFamily.m768693 D δ a 1) / (a 1 * ι la) - mixed_anticommutator_eq_scaled_delta) / ι π) δ) ≤ max 1 (u (a 1)) ^ 3 := fun δ u hu hδ => by
    obtain ⟨-, p1⟩ := normalized_derivation_bound hs δ u hu hδ
    show u ((-(ι κ * EquivariantDomainFamily.m768693 D δ a 1) / (a 1 * ι la) - mixed_anticommutator_eq_scaled_delta) / ι π) ≤ _
    rw [show -(ι κ * EquivariantDomainFamily.m768693 D δ a 1) / (a 1 * ι la) = -(ι κ * (EquivariantDomainFamily.m768693 D δ a 1 / a 1)) / ι la by ring]
    rw [map_div₀, ne_zero_and_lt_one_of_order_one hu hπ, div_one]
    refine (u.map_sub _ _).trans (max_le ?_ (hy1 u hu))
    rw [map_div₀, ne_zero_and_lt_one_of_order_one hu hs.ne, div_one, Valuation.map_neg, u.map_mul]
    calc u (ι κ) * u (EquivariantDomainFamily.m768693 D δ a 1 / a 1) ≤ 1 * (u (ι la) * max 1 (u (a 1)) ^ 3) := mul_le_mul' (h_loc_692 u hu) p1
      _ = max 1 (u (a 1)) ^ 3 := by rw [ne_zero_and_lt_one_of_order_one hu hs.ne, one_mul, one_mul]
  by_cases h_loc_8506 : κ = 0
  · subst h_loc_8506
    refine ⟨-1, by norm_num, ⟨h_loc_12317, h_loc_13051, h_loc_11393, fun z d => Or.inl ?_⟩, ⟨h_loc_5971, h_loc_8628, h_loc_1024, fun z d => Or.inl ?_⟩⟩
    · simp
    · simp
  have h_loc_9582 : (8 : K) ≠ 0 := by
    intro h; have := congrArg norm h
    rw [show (8 : K) = 2 * 2 * 2 by norm_num, norm_mul, norm_mul, h2, norm_zero] at this; norm_num at this
  have h_loc_8113 : (8 * κ / π : K) ≠ 0 := div_ne_zero (mul_ne_zero h_loc_9582 h_loc_8506) hπ
  have hcc : ∀ z, eta_100 ((C.S z).wei_121 (ι (8 * κ / π))) = eta_100 ((C.S C.root).wei_121 (ι (8 * κ / π))) := by
    intro z
    have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) C.root y →
        eta_100 ((C.S y).wei_121 (ι (8 * κ / π))) = eta_100 ((C.S C.root).wei_121 (ι (8 * κ / π))) := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail y z _ hyz ih =>
        obtain ⟨d, d', he⟩ := hyz
        obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
        have e := (hl _ ((hT _).2.2.1)).2.1
        simp only [] at e
        rw [(C.S y).const, Int.cast_zero, mul_zero, sub_zero, (C.S z).size, (C.S y).size] at e
        rw [e, ih]
    exact key z (C.conn z)
  set θ := eta_100 ((C.S C.root).wei_121 (ι (8 * κ / π))) with hθ
  have h_ne_zero_417 : ∀ z, (C.S z).wei_121 (ι (8 * κ / π)) ≠ 0 := fun z => (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h_loc_8113)
  have exists_theta_ne_zero : θ < 0 := by
    have exists_affine_fourth_power_repr : (1 / 2 : ℝ) ≤ μ ^ 4 := by
      have := pow_le_pow_left₀ (real_value_pos_1 _).le hμ 4
      rwa [transport_pow_eq_half_pow _ 4 1 (by norm_num), pow_one] at this
    have h_ne_zero_678 : ‖(8 : K) * κ‖ = ‖2 * κ‖ / 4 := by
      rw [show (8 : K) * κ = 2 * 2 * (2 * κ) by ring, norm_mul, norm_mul, h2]; ring
    have lt : ‖(8 * κ / π : K)‖ < ‖(1 : K)‖ := by
      rw [norm_div, norm_one, div_lt_one (norm_pos_iff.2 hπ), h_ne_zero_678]
      have : (1 / 4 : ℝ) ≤ μ ^ 2 := by nlinarith [sq_nonneg μ]
      nlinarith [norm_nonneg (2 * κ)]
    have tez_100 := valuation_strict_mono_on_constants (hN C.root) lt
    rw [map_one, Valuation.map_one] at tez_100
    rcases (real_coordinate_nonpos (h_ne_zero_417 _) tez_100.le).lt_or_eq with h | h
    · exact h
    · exact absurd (weierstrass_derivation_substitution (h_ne_zero_417 _) one_ne_zero (by rw [h, multiplier_one]) (by rw [(C.S C.root).sum_compl_eq_zero_1, order_one_of_is_big_o])) tez_100.ne
  have h_loc_19994 : (8 : F) ≠ 0 := by rw [← map_ofNat ι 8]; exact (map_ne_zero _).2 h_loc_9582
  have h_loc_1698 : ∀ (z : C.V) (x m : F), x = ι (8 * κ / π) * (m / ι (8 * la)) →
      (C.S z).wei_121 m ≤ (C.S z).wei_121 (ι (8 * la)) * max 1 ((C.S z).wei_121 (a 1)) ^ 3 →
      (C.S z).wei_121 x = 0 ∨ eta_100 ((C.S z).wei_121 x) ≤ θ + (3 : ℕ) * max 0 (eta_100 ((C.S z).wei_121 (a 1))) := by
    intro z x m hx hm
    by_cases x0 : x = 0
    · left; rw [x0, Valuation.map_zero]
    right
    have eventually_zero_of_wronskian_eq_zero : max 1 ((C.S z).wei_121 (a 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have parameter_product_le_degree_1 : (C.S z).wei_121 (ι (8 * la)) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (mul_ne_zero h_loc_9582 hs.ne))
    have b : (C.S z).wei_121 x ≤ (C.S z).wei_121 (ι (8 * κ / π)) * max 1 ((C.S z).wei_121 (a 1)) ^ 3 := by
      rw [hx, (C.S z).wei_121.map_mul, map_div₀ (C.S z).wei_121]
      refine mul_le_mul_right ?_ _
      rw [div_le_iff₀ (zero_lt_iff.2 parameter_product_le_degree_1), mul_comm]; exact hm
    have := bounded_integral_lie_matrix_realization.ratio_multiplier_mono ((Valuation.ne_zero_iff _).2 x0) (mul_ne_zero (h_ne_zero_417 z) (pow_ne_zero _ eventually_zero_of_wronskian_eq_zero)) b
    rw [val_131 (h_ne_zero_417 z) (pow_ne_zero _ eventually_zero_of_wronskian_eq_zero), matrix_bounds_of_pow eventually_zero_of_wronskian_eq_zero, log_base_max_one (C.S z) exc_101, hcc z] at this
    exact this
  refine ⟨θ, exists_theta_ne_zero, ⟨h_loc_12317, h_loc_13051, h_loc_11393, fun z d => ?_⟩, ⟨h_loc_5971, h_loc_8628, h_loc_1024, fun z d => ?_⟩⟩
  · have embedding_comparison_of_general_type := (directional_minor_difference_bound (C.S z) hs _ (le_max_left _ _) (bounded_aeval_int z) (bp z) d).1
    refine h_loc_1698 z _ _ ?_ embedding_comparison_of_general_type
    simp only [map_div₀, map_mul, map_ofNat]
    field_simp
    ring
  · have embedding_comparison_of_general_type := (directional_minor_difference_bound (C.S z) hs _ (le_max_left _ _) (bounded_aeval_int z) (bp z) d).2
    have e := h_loc_1698 z (-((fun δ => (-(ι κ * EquivariantDomainFamily.m768693 D δ a 1) / (a 1 * ι la) - mixed_anticommutator_eq_scaled_delta) / ι π) ((C.S z).δ d) -
      (fun δ => (-(ι κ * EquivariantDomainFamily.m768693 D δ a 1) / (a 1 * ι la) - mixed_anticommutator_eq_scaled_delta) / ι π) (C.S z).δ0)) _ ?_ embedding_comparison_of_general_type
    · rw [Valuation.map_neg] at e; exact e
    · simp only [map_div₀, map_mul, map_ofNat]
      field_simp
      ring
end small_parameter_norm_estimate

end w_arith.ValueGroupArithmetic.ValuationNorm
