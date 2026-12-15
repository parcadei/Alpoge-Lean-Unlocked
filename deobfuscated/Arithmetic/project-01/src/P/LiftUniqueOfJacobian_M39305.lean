import P.SharpConductorHypotheses_M17918
import P.IsIntegralOfPrimeLocalTests_M26928
import P.AdjointCommutatorEstimate_M89121
import P.AevalPreservesCongruence_M41436
set_option autoImplicit false

namespace ProjectiveVarieties_1.C
open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces_1 ProjectiveVarieties_1.B ProjectiveVarieties_1.BirationalCase_1 DedekindArithmetic_2
open IntermediateField hiding map

theorem DedekindArithmetic_2.lift_unique_of_jacobian {Ω R R' : Type} [Field Ω] [Field R] [Field R'] [Algebra Ω R] [Algebra Ω R'] {N : ℕ} {P : Ideal (is_polynomial_map N Ω)} {x : Fin N → R} {x' : Fin N → R'}
    (h : IsFunctionField_1 P x) (h' : IsFunctionField_1 P x') : Nonempty (R ≃ₐ[Ω] R') := by
  have e : ∀ f m, IsHomogeneous f m → (aeval x f = 0 ↔ aeval x' f = 0) := fun f m q => (h.1 f m q).symm.trans (h'.1 f m q)
  have z : ∀ l, x l = 0 ↔ x' l = 0 := fun l => by simpa using e (X l) 1 (isHomogeneous_X _ _)
  by_cases n : ∃ l, x l ≠ 0
  · obtain ⟨l, n⟩ := n
    have n' := mt (z l).2 n
    refine special_linear_polynomial_differential_condition.symplectic_similitude_product_transport (special_linear_polynomial_differential_condition.isi_100 n h.2) (special_linear_polynomial_differential_condition.isi_100 n' h'.2) fun f => ?_
    obtain ⟨g, p, q⟩ := special_linear_polynomial_differential_condition.exists_homogeneous_specialization l f
    exact (q R x n).symm.trans ((e g _ p).trans (q R' x' n'))
  · have k : ∀ l, x l = 0 := fun l => by_contra fun r => n ⟨l, r⟩
    refine special_linear_polynomial_differential_condition.symplectic_similitude_product_transport (y := (0 : Fin N → R)) (y₂ := (0 : Fin N → R')) (top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun w ⟨i, j, a⟩ => ⟨i, by simp [a, k]⟩)))
      (top_unique (h'.2.ge.trans (adjoin.mono _ _ _ fun w ⟨i, j, a⟩ => ⟨i, by simp [a, (z i).1 (k i)]⟩))) fun f => by simp

theorem polynomial_system_of_conductor : SharpConductorHypotheses → bounded_polynomial_ideal_of_point_transfer → arithmetic_local_condition → function_field_aut_card_bound → integral_arithmetic_bound → intermediate_field_family_card_bound → point_set_with_small_value_inclusion.residue_model_polynomial_vector_condition := by
  intro o ⟨c₁, p₁, h₁⟩ ⟨c₂, p₂, h₂⟩ ⟨c₃, p₃, h₃⟩ ⟨c₄, p₄, h₄⟩ exists_ring_maps_with_nilpotent_images
  have ad := fun f g a b => ((o.primitive_recursive f g).2 a b).1
  have scaled_det_eq_of_mem_span := fun f g a b => ((o.primitive_recursive f g).2 a b).2.1
  refine ⟨fun σ => c₁ σ + (c₂ σ + (c₄ (σ + c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ)), ad _ _ p₁ (ad _ _ p₂ (ad _ _ (scaled_det_eq_of_mem_span _ _ (p₄.comp (ad _ _ .id p₃))
    (ad _ _ (scaled_det_eq_of_mem_span _ _ (.const 2) p₃) (.const 1))) (scaled_det_eq_of_mem_span _ _ p₃ p₃))), ?_⟩
  rintro N n d K _ _ S _ rfl
  obtain ⟨com_109, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_places_discriminant_bound S
  generalize hσ : N + d + finrank ℚ K = σ
  refine ⟨fun I g => ?_, ?_⟩
  · obtain ⟨L, R, _, _, _, _, _, x, t, χ, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩ := h₁ σ N n d K S hσ.le I g
    exact ⟨L, R, _, ‹_›, _, _, _, x, t, χ, a1.trans le_self_add, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack.trans le_self_add,
      fun α => (a7 α).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_self_add) (zero_le_one.trans shifted_commutator_sandwich_eq_zero))⟩
  obtain ⟨T, t1, t2⟩ := h₂ σ N n d K S hσ.le
  refine (count_1 (s := Birational_1 K) (Real.exp_pos ((c₄ (σ + c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ : ℕ) * EffectiveCase_1.cond_1 S)).le t2 fun J ultrascale_bound_1 => ?_).imp fun U u =>
    ⟨u.1.trans ((mul_le_mul_of_nonneg_right t1 (Real.exp_pos _).le).trans ?_), u.2⟩
  swap
  · rw [← Real.exp_add, ← add_mul, ← Nat.cast_add]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_add_self) (zero_le_one.trans shifted_commutator_sandwich_eq_zero))
  by_cases ex : ∃ I, Birational_1 (AlgebraicClosure K) I J
  swap
  · exact ⟨∅, by simpa using (Real.exp_pos _).le, fun I _ b => (ex ⟨I, b⟩).elim⟩
  obtain ⟨-, R, _, _, -, z, -, hz⟩ := ex
  letI := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq fun _ => rfl
  have a1 := h₃ σ N n d K S hσ.le J R z ultrascale_bound_1 hz
  have : Finite (R ≃ₐ[AlgebraicClosure K] R) := ENat.card_lt_top.1 (a1.trans_lt (ENat.coe_lt_top _))
  have a2 : Nat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c₃ σ := by rw [ENat.card_eq_coe_natCard] at a1; exact_mod_cast a1
  have m0 := Nat.mul_pos (Nat.card_pos (α := R ≃ₐ[AlgebraicClosure K] R)) com_109
  obtain ⟨𝓛, l1, exists_square_decomposition_of_quartic⟩ := h₄ (σ + c₃ σ) K (AlgebraicClosure K) _ (by omega) m0
  have exi_145 : ∀ {I : Ideal (is_polynomial_map N K)} {x : Fin N → R} {W : IntermediateField K R}, IsFunctionField_1 (I.map (map (algebraMap K (AlgebraicClosure K)))) x →
      W = adjoin K {w | ∃ i j, w = x i / x j} → ∃ y : Fin N → W, IsFunctionField_1 (I.map (map (algebraMap K K))) y :=
    fun h w => exists_prime_le_of_derivative_det_not_mem h (o.field N K _ _).1 (fun f m q c => special_linear_polynomial_differential_condition.scalar_of_preserves_annihilator q c _) w
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence⟩ := exists_independent_subfamily_span_eq (p := fun (I : Ideal (is_polynomial_map N K)) (W : IntermediateField K R) => PointTransferHypotheses n d S I ∧ ∃ x : Fin N → R,
      IsFunctionField_1 (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ W = adjoin K {w | ∃ i j, w = x i / x j})
    (exists_ring_maps_with_nilpotent_images K (AlgebraicClosure K) R _ _ (c₃ σ) 𝓛 (fun L r => exists_square_decomposition_of_quartic L (r.trans (Nat.cast_le.2 le_add_self))) a1
      (fun W ⟨I, _, x, h, w⟩ => ⟨(exi_145 h w).elim fun y q => special_linear_polynomial_differential_condition.fg_of_adjoin_ratios_eq_top q.2, fun a q => by
          obtain ⟨b, r⟩ := exists_iterate_stable_prime_subset h (q.algHom W.val) (intermediate_field_analyticity_2.exists_valuation_extension_adjoin (w.le a.2))
          exact mem_bot.2 ⟨b, Subtype.ext r⟩, top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun r m => w.ge (subset_adjoin _ _ m)))⟩)
      fun W ⟨I, g, x, h, w⟩ W' ⟨I', g', x', h', w'⟩ O τ α β q i c a b => o.height_one_condition N n d K _ R S I I' x x' O τ α β g g' h h' (by
          have r := (O.valuation_le_one_iff _).2 (q _ rfl)
          rw [map_inv₀, map_natCast, map_inv₀] at r
          exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O _)) ((inv_le_one₀ (O.valuation.pos_iff.2 (Nat.cast_ne_zero.2 m0.ne'))).1 r)) i c
        fun i j => ⟨a _ (w.ge (subset_adjoin _ _ ⟨i, j, rfl⟩)), b _ (w'.ge (subset_adjoin _ _ ⟨i, j, rfl⟩))⟩)
  refine ⟨U, exists_exponential_counting_parameters (abs_nonneg _) shifted_commutator_sandwich_eq_zero mul_106 a2 l1 u1, fun I g ⟨R', _, _, x, x', h, h'⟩ => ?_⟩
  obtain ⟨e⟩ := DedekindArithmetic_2.lift_unique_of_jacobian h' hz
  obtain ⟨I', m, -, y, q, w⟩ := mem_subfield_of_algebraic_sequence I _ ⟨g, _, aeval_preserves_congruence e h, rfl⟩
  obtain ⟨s, s1⟩ := exi_145 (aeval_preserves_congruence e h) rfl
  obtain ⟨s', s2⟩ := exi_145 q w
  exact ⟨I', m, _, _, _, s, s', s1, s2⟩

end ProjectiveVarieties_1.C
