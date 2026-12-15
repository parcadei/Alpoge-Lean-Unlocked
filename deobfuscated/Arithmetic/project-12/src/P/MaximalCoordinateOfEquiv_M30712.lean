import P.BaseCondition_M31026
import P.ExistsRationalIntertwinerOfWeightVanis_M07930
import P.MultiplierOne_M02490

noncomputable section
namespace w_arith.distance_configuration_condition
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {v w : Valuation F Γ}
theorem finite_valuation_support : (valuation_domain_1 D u).Finite := (finite_adapted_coordinates u).union
  (((Set.finite_range fun q : Fin 4 × Fin 4 => exists_integral_adjoint_separator D (u q.1 / u q.2)).union
    (Set.toFinite {exists_auxiliary_polynomial_degree_bound D u ^ 4, (∏ i, u i) ^ 3})).subset (by
      rintro g (⟨i, j, rfl⟩ | h)
      exacts [Or.inl ⟨(i, j), rfl⟩, Or.inr h]))
theorem maximal_coordinate_of_equiv (e : v.IsEquiv w) {i : Fin 4} (h : v (u i) = n746359 v u) : w (u i) = n746359 w u :=
  valuation_max_four_eq.2 fun j => (e _ _).1 (valuation_max_four_eq.1 h j)
theorem valuation_exponent_eq_of_normalized (hu : ∀ i, u i ≠ 0) (wed_100 : Place_1 K v) (hw : Place_1 K w) (e : v.IsEquiv w) {s t : F} (hs : sum_109 (v s) = 1)
    (ht : sum_109 (w t) = 1) (i : Fin 4) : valuation_pow_degree_le_of_total_degree_le v u i = valuation_pow_degree_le_of_total_degree_le w u i := by
  have s0 : s ≠ 0 := fun z => by simp [z, sum_compl_eq_zero_of_nonneg] at hs
  have key : ∀ g, g ≠ 0 → v g ≤ 1 → sum_109 (w g) = sum_109 (v g) * sum_109 (w s) := fun g symmetric_shear_conjugation h => by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((valuation_le_one_iff_nonneg wed_100).1 h)
    have a : sum_109 (v g) = sum_109 (v (s ^ n)) := by rw [map_pow, sum_compl_coordinates_pow (valuation_pos_of_ne_zero v s0).ne', hs, hn, mul_one]
    rw [le_antisymm ((e _ _).1 ((valuation_entry_le_factor_mul_norm_sq wed_100 symmetric_shear_conjugation (pow_ne_zero n s0)).2 a.ge))
      ((e _ _).1 ((valuation_entry_le_factor_mul_norm_sq wed_100 (pow_ne_zero n s0) symmetric_shear_conjugation).2 a.le)), map_pow, sum_compl_coordinates_pow (valuation_pos_of_ne_zero w s0).ne', hn]
  have a := key t (fun z => by simp [z, sum_compl_eq_zero_of_nonneg] at ht) (e.le_one_iff_le_one.2 ((valuation_le_one_iff_nonneg hw).2 (by omega)))
  have b : sum_109 (w s) = 1 := Int.eq_one_of_mul_eq_one_left
    ((valuation_le_one_iff_nonneg hw).1 (e.le_one_iff_le_one.1 ((valuation_le_one_iff_nonneg wed_100).2 (by omega)))) (a.symm.trans ht)
  obtain ⟨k, hk⟩ := exists_tuple_max_index v u
  rw [valuation_pow_degree_le_of_total_degree_le, valuation_pow_degree_le_of_total_degree_le, ← maximal_coordinate_of_equiv e hk, ← hk, ← sum_compl_coordinates_map_div (hu i) (hu k), ← sum_compl_coordinates_map_div (hu i) (hu k), key _ (div_ne_zero (hu i) (hu k))
    (by rw [map_div₀, div_le_one₀ (valuation_pos_of_ne_zero v (hu k))]; exact valuation_max_four_eq.1 hk i), b, mul_one]
theorem coordinate_exponent_comp_perm (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : valuation_pow_degree_le_of_total_degree_le v (u ∘ σ) i = valuation_pow_degree_le_of_total_degree_le v u (σ i) := by
  rw [valuation_pow_degree_le_of_total_degree_le, valuation_quadruple_perm]; rfl
end

theorem valuation_condition_of_binary_coordinates (sum_imaginary_smul_eq : base_condition_1) (nonpos_of_binary_coordinates : auxiliary_condition_27) : valuation_field_condition_18 := by
  intro hG hQ hR hE hY K F _ _ _ _ _ D u s hD hC hA f
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  obtain ⟨v, wed_100, j, hj⟩ : ∃ v : Valuation F Γ, Place_1 K v ∧ ∃ j, v (u 0) < v (u j) := by
    by_contra c
    choose k hk using fun j => hD.const (u j / u 0) fun v wed_100 => by
      rw [map_div₀, div_le_one₀ (valuation_pos_of_ne_zero v (s.ne 0))]; exact le_of_not_gt fun z => c ⟨v, wed_100, j, z⟩
    obtain ⟨i, j, h⟩ := s.mat_109
    exact h (by rw [← div_div_div_cancel_right₀ (s.ne 0), hk, hk, ← map_div₀, Derivation.map_algebraMap])
  have hk : ∀ i l, ∃ c : K, v (u i) = v (u l) → v (exists_integral_adjoint_separator D (u i / u l) - algebraMap K F c) < 1 := fun i l => by
    by_cases a : v (u i) = v (u l)
    · have b : v (u i / u l) = 1 := by rw [map_div₀, a, div_self (valuation_pos_of_ne_zero v (s.ne l)).ne']
      exact (ValueGroupArithmetic.ValuationRestriction_3.exists_specialization_algebra hC wed_100 (div_ne_zero (s.ne 0) (s.ne j))
        (by rwa [map_div₀, div_lt_one₀ (valuation_pos_of_ne_zero v (s.ne j))]) (y := exists_integral_adjoint_separator D (u i / u l))
        (by rw [exists_integral_adjoint_separator, map_div₀, b, div_one]; exact hD.reg v wed_100 _ b.le)).imp fun _ z _ => z
    · exact ⟨0, fun z => (a z).elim⟩
  choose k hk using hk
  have sum_range_mul_projector : ∀ σ : Equiv.Perm (Fin 4), four_integer_conditions K (u ∘ σ) fun _ e => e = 0 ∨ 7 ≤ e := fun σ w a b i => by
    rw [coordinate_exponent_comp_perm]; exact f w a b _
  choose T₀ rational_box_approximation_of_coordinates hT using fun σ : Equiv.Perm (Fin 4) => nonpos_of_binary_coordinates hE K F D _ (s.exists_perm_iff_constant_on_classes σ) hC (sum_range_mul_projector σ) (k (σ 2) (σ 3))
  obtain ⟨B, T, spec_sup_to_inverse, h_arg_2284, evr_100, blm_100, t1, t2⟩ : ∃ (B : Set F) (T : (F → F) → (F → F) → Set F), B.Finite ∧
      (∀ δ q, (T δ q).Finite) ∧ (∀ σ : Equiv.Perm (Fin 4), valuation_domain_1 D (u ∘ σ) ⊆ B) ∧ (∀ m, intertwining_condition ((k 1 3)⁻¹ • D) (derivation_bound_of_galois m u) ∈ B) ∧
      (∀ δ q, tendsto_padic_of_pow_dvd_sub D u (k 1 3) (k 2 3) δ ⊆ T δ q) ∧ ∀ (σ : Equiv.Perm (Fin 4)) δ q, valuation_locus D δ q (u ∘ σ) ⊆ T δ q ∧
        valuation_set D δ (u ∘ σ) ⊆ T δ q ∧ T₀ σ ⊆ T δ q :=
    ⟨(⋃ σ : Equiv.Perm (Fin 4), valuation_domain_1 D (u ∘ σ)) ∪ Set.range fun m => intertwining_condition ((k 1 3)⁻¹ • D) (derivation_bound_of_galois m u),
      fun δ q => tendsto_padic_of_pow_dvd_sub D u (k 1 3) (k 2 3) δ ∪ ⋃ σ : Equiv.Perm (Fin 4), valuation_locus D δ q (u ∘ σ) ∪ (valuation_set D δ (u ∘ σ) ∪ T₀ σ),
      (Set.finite_iUnion fun _ => finite_valuation_support).union (Set.finite_range _), fun δ _ => (finite_padic_exceptional_set _ _ δ).union
        (Set.finite_iUnion fun σ => (bounded_multi_indices_finite _ _).union ((bounded_multi_indices_finite _ _).union (rational_box_approximation_of_coordinates σ))),
      fun σ _ h => Or.inl (Set.mem_iUnion.2 ⟨σ, h⟩), fun m => Or.inr ⟨m, rfl⟩, fun _ _ _ h => Or.inl h,
      fun σ _ _ => ⟨fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inl h⟩),
        fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inr (Or.inl h)⟩),
        fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inr (Or.inr h)⟩)⟩⟩
  obtain ⟨C, ⟨l, hl⟩, torsion_vanishing_of_degree_bound⟩ := hA B T spec_sup_to_inverse h_arg_2284
  have exi_122 : ∀ σ : Equiv.Perm (Fin 4), LevelSeven_1.exists_valuation_adapted_coordinates (u ∘ σ) ⊆ B := fun σ _ h => evr_100 σ (Or.inl h)
  have ub : ∀ i, u i ∈ B := fun i => exi_122 1 (Or.inl ⟨i, rfl⟩)
  obtain ⟨x0, d0, v', e', hv'⟩ := torsion_vanishing_of_degree_bound v wed_100 (by_contra fun c => hj.not_ge ((valuation_entry_le_factor_mul_norm_sq wed_100 (s.ne j) (s.ne 0)).2 (by
    rw [not_not.1 fun z => c ⟨_, ub 0, z⟩, not_not.1 fun z => c ⟨_, ub j, z⟩])))
  have e : v.IsEquiv v' := Valuation.isEquiv_iff_val_le_one.2 (e' _)
  have v0 : v' (u 0) < n746359 v' u := (valuation_le_coordinate_bound _ _ _).lt_of_ne fun z => hj.not_ge (valuation_max_four_eq.1 (maximal_coordinate_of_equiv e.symm z) j)
  have hk' : ∀ i l, v' (u i) = v' (u l) → v' (exists_integral_adjoint_separator D (u i / u l) - algebraMap K F (k i l)) < 1 := fun i l a =>
    e.lt_one_iff_lt_one.1 (hk i l (le_antisymm ((e _ _).2 a.le) ((e _ _).2 a.ge)))
  have key : ∀ x d w, directional_valuation_condition_1 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d w → ∀ i, valuation_pow_degree_le_of_total_degree_le w u i = 0 ∨ valuation_pow_degree_le_of_total_degree_le w u i = 8 := by
    by_cases z : exists_transformed_value_lt_threshold D (C.S C.root).wei_121 u
    · obtain ⟨i, hi⟩ := z
      obtain ⟨σ, h_loc_2974, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧
          LevelSeven_1.o153732 D (C.S C.root).wei_121 (u ∘ σ) < LevelSeven_1.f670928 D (C.S C.root).wei_121 (u ∘ σ) :=
        ⟨Equiv.swap 1 i.succ, Equiv.swap_apply_of_ne_of_ne (by decide) i.succ_ne_zero.symm, hi.trans_eq (valuation_invariant_perm _ _ _).symm⟩
      obtain ⟨L, Θ, h⟩ := hR K F D _ (s.exists_perm_iff_constant_on_classes σ) (sum_range_mul_projector σ) B (exi_122 σ) (C.mono fun δ q => (t2 σ δ q).1) C.root hσ
      replace h : ∀ y, valuation_pair_condition_1 (u ∘ σ) (C.S y) L Θ ∧ ComplexPeriodPresentation (u ∘ σ) (C.S y) L Θ := h
      have := (hT σ B T C L Θ (evr_100 σ) (fun δ q => (t2 σ δ q).2) h
        ⟨x0, d0, v', hv', by rwa [valuation_quadruple_perm, Function.comp_apply, h_loc_2974], hk' _ _⟩).resolve_right fun c =>
          hY K F D _ (s.exists_perm_iff_constant_on_classes σ) (sum_range_mul_projector σ) B (evr_100 σ) (C.mono fun δ q => (t2 σ δ q).2.1) L Θ fun x => ⟨(h x).1, c x⟩
      intro x d w hw i
      simpa only [coordinate_exponent_comp_perm, Equiv.apply_symm_apply] using this x d w hw (σ.symm i)
    · have C1 : ∀ δ q, valuation_locus D δ q u ⊆ T δ q := fun δ q => (t2 1 δ q).1
      have bu : LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B := exi_122 1
      obtain ⟨not_countable_image_ball, L, h_loc_19327, h_loc_18633, hL⟩ := sum_imaginary_smul_eq hG hQ K F D u s f B bu (C.mono C1) ⟨C.root, z⟩
      obtain ⟨x, mv⟩ := (C.mono C1).mat_109 s bu
      obtain ⟨E, θ, η, t, h⟩ := galois_padic_limit_estimate s f (fun m => ⟨ub m, blm_100 m⟩) t1 hl ⟨⟨x, (C.differentiable_on_fderiv_apply s bu x).some⟩, mv⟩
        (fun e m a i => not_countable_image_ball e.1 e.2 m i a) h_loc_19327 h_loc_18633 hL (e0 := ⟨x0, d0⟩) hv' v0 (hk' 1 3) (hk' 2 3)
      exact fun x d w hw => h.exists_complementary_rational_matrices (e := ⟨x, d⟩) hw
  rintro w hw ⟨t, ht⟩ i
  by_cases c : ∃ g ∈ B, sum_109 (w g) ≠ 0
  · obtain ⟨x, d, w', a, b⟩ := torsion_vanishing_of_degree_bound w hw c
    obtain ⟨t', ht'⟩ := b.2.1
    rw [valuation_exponent_eq_of_normalized s.ne hw b.1 (Valuation.isEquiv_iff_val_le_one.2 (a _)) ht ht']
    exact key x d w' b i
  · obtain ⟨n, hn⟩ := exists_tuple_max_index w u
    left
    rw [valuation_pow_degree_le_of_total_degree_le, ← hn, not_not.1 fun z => c ⟨_, ub i, z⟩, not_not.1 fun z => c ⟨_, ub n, z⟩, sub_self]

end w_arith.distance_configuration_condition
