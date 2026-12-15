import P.ShafarevichOfFieldBounds_M99734
import P.ExistsUniformValuationBoundOfIsAlgebra_M02018
import P.LiftUniqueOfJacobian_M39305
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces_1 ProjectiveVarieties_1.B ProjectiveVarieties_1.BirationalCase_1 ProjectiveVarieties_1.C ProjectiveVarieties_1.C.DedekindArithmetic_2
open IntermediateField hiding map

namespace ProjectiveVarieties_1.L

theorem finite_ideal_condition_of_extension : SharpConductorHypotheses → dedekind_domain_arithmetic_condition_1 → dedekind_arithmetic_property_1 → dedekind_integrality_condition_6 → intermediate_field_family_card_bound → valuation_coloring_condition := by
  intro o ⟨c₂, p₂, h₂⟩ ⟨c₃, p₃, h₃⟩ ⟨c₄, p₄, h₄⟩ exists_ring_maps_with_nilpotent_images
  have ad := fun f g a b => ((o.primitive_recursive f g).2 a b).1
  have scaled_det_eq_of_mem_span := fun f g a b => ((o.primitive_recursive f g).2 a b).2.1
  refine ⟨fun σ => c₂ σ + (c₄ (c₃ σ) + (2 * c₃ σ + 1) + c₃ σ * c₃ σ + 1) + 1, ad _ _ (ad _ _ p₂ (ad _ _ (ad _ _ (ad _ _
    (p₄.comp p₃) (ad _ _ (scaled_det_eq_of_mem_span _ _ (.const 2) p₃) (.const 1))) (scaled_det_eq_of_mem_span _ _ p₃ p₃)) (.const 1))) (.const 1), ?_⟩
  intro σ N n d K _ _ S hσ
  beta_reduce
  obtain ⟨com_109, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_places_discriminant_bound S
  have r2 : 2 ≤ 2 * finrank ℚ K := Nat.le_mul_of_pos_right 2 finrank_pos
  obtain ⟨T, t1, t2⟩ := h₂ σ N n d K S hσ
  refine (count_1 (s := Birational_1 K) (Real.exp_pos (((2 * finrank ℚ K) ^ c₄ (c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ : ℕ) *
    EffectiveCase_1.cond_1 S)).le t2 fun J ultrascale_bound_1 => ?_).imp fun U u =>
      ⟨u.1.trans ((mul_le_mul_of_nonneg_right t1 (Real.exp_pos _).le).trans ?_), u.2⟩
  swap
  · rw [← Real.exp_add, ← add_mul]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans shifted_commutator_sandwich_eq_zero))
    exact_mod_cast local_matrix_subgroup.ad r2 le_rfl (local_matrix_subgroup.ad r2 (local_matrix_subgroup.exists_bounded_conjugate_cocharacter le_rfl (local_matrix_subgroup.exists_uniform_bound_of_small_sq_integral r2 _)) (local_matrix_subgroup.exists_uniform_bound_of_small_sq_integral r2 _))
  by_cases ex : ∃ I, Birational_1 (AlgebraicClosure K) I J
  swap
  · exact ⟨∅, by simpa using (Real.exp_pos _).le, fun I _ b => (ex ⟨I, b⟩).elim⟩
  obtain ⟨-, R, _, _, -, z, -, hz⟩ := ex
  letI := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq fun _ => rfl
  have a1 := h₃ σ N n d K S hσ J R z ultrascale_bound_1 hz
  have : Finite (R ≃ₐ[AlgebraicClosure K] R) := ENat.card_lt_top.1 (a1.trans_lt (ENat.coe_lt_top _))
  have a2 : Nat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c₃ σ := by rw [ENat.card_eq_coe_natCard] at a1; exact_mod_cast a1
  have m0 := Nat.mul_pos (Nat.card_pos (α := R ≃ₐ[AlgebraicClosure K] R)) com_109
  obtain ⟨𝓛, l1, exists_square_decomposition_of_quartic⟩ := h₄ (c₃ σ) K (AlgebraicClosure K) _ m0
  have exi_145 : ∀ {I : Ideal (is_polynomial_map N K)} {x : Fin N → R} {W : IntermediateField K R}, IsFunctionField_1 (I.map (map (algebraMap K (AlgebraicClosure K)))) x →
      W = adjoin K {w | ∃ i j, w = x i / x j} → ∃ y : Fin N → W, IsFunctionField_1 (I.map (map (algebraMap K K))) y :=
    fun h w => exists_prime_le_of_derivative_det_not_mem h (o.field N K _ _).1 (fun f m q c => special_linear_polynomial_differential_condition.scalar_of_preserves_annihilator q c _) w
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence⟩ := exists_independent_subfamily_span_eq (p := fun (I : Ideal (is_polynomial_map N K)) (W : IntermediateField K R) => PointTransferHypotheses n d S I ∧ ∃ x : Fin N → R,
      IsFunctionField_1 (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ W = adjoin K {w | ∃ i j, w = x i / x j})
    (exists_ring_maps_with_nilpotent_images K (AlgebraicClosure K) R _ _ (c₃ σ) 𝓛 exists_square_decomposition_of_quartic a1
      (fun W ⟨I, _, x, h, w⟩ => ⟨(exi_145 h w).elim fun y q => special_linear_polynomial_differential_condition.fg_of_adjoin_ratios_eq_top q.2, fun a q => by
          obtain ⟨b, r⟩ := exists_iterate_stable_prime_subset h (q.algHom W.val) (C.intermediate_field_analyticity_2.exists_valuation_extension_adjoin (w.le a.2))
          exact mem_bot.2 ⟨b, Subtype.ext r⟩, top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun r m => w.ge (subset_adjoin _ _ m)))⟩)
      fun W ⟨I, g, x, h, w⟩ W' ⟨I', g', x', h', w'⟩ O τ α β q i c a b => o.height_one_condition N n d K _ R S I I' x x' O τ α β g g' h h' (by
          have r := (O.valuation_le_one_iff _).2 (q _ rfl)
          rw [map_inv₀, map_natCast, map_inv₀] at r
          exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O _)) ((inv_le_one₀ (O.valuation.pos_iff.2 (Nat.cast_ne_zero.2 m0.ne'))).1 r)) i c
        fun i j => ⟨a _ (w.ge (subset_adjoin _ _ ⟨i, j, rfl⟩)), b _ (w'.ge (subset_adjoin _ _ ⟨i, j, rfl⟩))⟩)
  refine ⟨U, exists_exponential_counting_parameters (abs_nonneg _) shifted_commutator_sandwich_eq_zero mul_106 a2 l1 u1, fun I g ⟨R', _, _, x, x', h, h'⟩ => ?_⟩
  obtain ⟨e⟩ := C.DedekindArithmetic_2.lift_unique_of_jacobian h' hz
  obtain ⟨I', m, -, y, q, w⟩ := mem_subfield_of_algebraic_sequence I _ ⟨g, _, aeval_preserves_congruence e h, rfl⟩
  obtain ⟨s, s1⟩ := exi_145 (aeval_preserves_congruence e h) rfl
  obtain ⟨s', s2⟩ := exi_145 q w
  exact ⟨I', m, _, _, _, s, s', s1, s2⟩

end ProjectiveVarieties_1.L
