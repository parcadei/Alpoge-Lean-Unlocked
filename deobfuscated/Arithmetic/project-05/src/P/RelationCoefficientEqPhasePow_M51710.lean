import P.NormalLevelIterationBound_M43331
import P.PlaceDegreePair_M52682
import P.ExistsAuxiliaryOfOrbitApproximation_M01556

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open Finset Matrix w_arith.AbelianHeights_1 MvPolynomial ArithmeticAnalysis

variable {R S : Type} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S] {g M : ℕ} {ζ : R}
  {y : paired_residue_indices (Fin g) M → R}

theorem finite_matrix_condition_map_iff {φ : R →+* S} (h : Function.Injective φ) :
    finite_matrix_family_condition_2 (φ ζ) (φ ∘ y) ↔ finite_matrix_family_condition_2 ζ y := by
  have h₁ : ∀ j, φ ζ ^ j = 1 ↔ ζ ^ j = 1 := fun j => by rw [← map_pow, map_eq_one_iff φ h]
  refine and_congr (by simp only [ne_eq, h₁]) (and_congr (by
    simp only [Function.comp, map_ne_zero_iff φ h]) ?_)
  rw [← matrix_complexity_map h (augmented_coordinate_array ζ), ← matrix_complexity_map h fun o : Option _ => o.elim _ (augmented_coordinate_array ζ)]
  refine Eq.congr (congrArg _ (funext fun o => funext fun μ => ?_)) (by simp only [map_augmented_coordinate_array])
  cases o <;> simp [map_augmented_coordinate_array]

theorem finite_matrix_family_condition_2.is_primitive_root_of_matrix_condition (h : finite_matrix_family_condition_2 ζ y) (hM : M ≠ 0) : IsPrimitiveRoot ζ (2 * M ^ 2) := by
  exact .mk_of_lt ζ (by positivity) h.1.1 fun j h₀ hj => h.1.2 j (mem_Ioo.2 ⟨h₀, hj⟩)

private theorem scaled_pairing_iff_congruent (hM : M ≠ 0) (h₄ : 4 ∣ M) (b : paired_residue_indices (Fin g) M)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    SubmodulePreorder (M / 2) (integer_series_to_laurent b) ((M / 4) • l) ↔
      congruent_mod_valuation 2 (residue_period_coordinates b) (torsion_card_le_degree_pow 4 l) := by
  obtain ⟨m, rfl⟩ := h₄
  have m₀ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  have key (u : ℕ) (v k : ℤ) : (u : ℝ) / (4 * m : ℕ) - ((4 : ℕ) : ℝ)⁻¹ * v = ((2 : ℕ) : ℝ)⁻¹ * k ↔
      (u : ℤ) - m * v = (2 * m : ℕ) * k := by
    rw [← Int.cast_inj (α := ℝ)]
    push_cast
    field_simp
    constructor <;> intro h <;> linarith
  rw [show 4 * m / 2 = 2 * m by omega, show 4 * m / 4 = m by omega]
  simp only [SubmodulePreorder, congruent_mod_valuation, torsion_card_le_degree_pow, residue_period_coordinates, period_lattice_vector, integer_series_to_laurent,
    Prod.ext_iff, funext_iff, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, key,
      forall_and]
  refine ⟨fun ⟨h, h'⟩ => ?_, fun ⟨k, h, h'⟩ => ⟨fun i => ⟨_, h i⟩, fun i => ⟨_, h' i⟩⟩⟩
  choose k hk using h
  choose k' hk' using h'
  exact ⟨(k, k'), hk, hk'⟩

theorem exists_character_iff (hM : M ≠ 0) (h₄ : 4 ∣ M) (p : paired_residue_indices (Fin g) M → Prop) :
    (∀ a : paired_residue_indices (Fin g) 4, ∃ b, SubmodulePreorder (M / 2) (integer_series_to_laurent b) ((M / 4) • integer_series_to_laurent a) ∧
      p b) ↔ ∃ χ, relation_map_condition χ ∧ ∀ c, p (χ c) := by
  simp only [scaled_pairing_iff_congruent hM h₄]
  refine ⟨fun h => ?_, fun ⟨χ, hχ, hp⟩ a => (hχ _ (level_zero_iff_exists_torsion.2 ⟨_, rfl⟩)).elim fun c hc =>
    ⟨_, hc, hp c⟩⟩
  choose χ h₁ h₂ using fun c : paired_residue_indices (Fin g) 2 => h (fun i => (c.1 i).castLE (by
    norm_num), fun i => (c.2 i).castLE (by norm_num))
  refine ⟨χ, fun q hq => ?_, h₂⟩
  obtain ⟨l, rfl⟩ := level_zero_iff_exists_torsion.1 hq
  have lt (x : ℤ) : (x % 2).toNat < 2 := by omega
  refine ⟨(fun i => ⟨_, lt (l.1 i)⟩, fun i => ⟨_, lt (l.2 i)⟩), (h₁ _).trans
    (congruent_mod_valuation.symm ⟨(fun i => l.1 i / 2, fun i => l.2 i / 2), ?_⟩)⟩
  have key (x : ℤ) :
    ((4 : ℕ) : ℝ)⁻¹ * x - ((4 : ℕ) : ℝ)⁻¹ * (((x % 2).toNat : ℤ) : ℝ) = ((2 : ℕ) : ℝ)⁻¹ *
    (x / 2 : ℤ) := by
    have := congrArg (Int.cast : ℤ → ℝ) (show x = (x % 2).toNat + 2 * (x / 2) by omega)
    push_cast at this ⊢
    linarith
  exact Prod.ext (funext fun i => key _) (funext fun i => key _)

theorem theta_aeval_zero_of_vanishing (hM : M ≠ 0) {G : MvPolynomial (Der_100 g M) ℂ}
    (h : ∀ q ∈ residue_function_set g M, eval q G = 0) : aeval (theta_power_series M (complex_phase (2 / M ^ 2))) G = 0 := by
  have one : is_period_matrix (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := ⟨isSymm_one.smul _, by
    convert PosDef.one (n := Fin g) (R := ℝ) using 1
    ext i j
    by_cases e : i = j <;> simp [one_apply, e]⟩
  obtain ⟨ξ, hξ⟩ := exists_period_of_symmetric hM one.1
  refine has_fourier_expansion_2.integral_frame_root_estimate (H := {ξ | is_period_matrix (exists_pos_period_on M ξ)}) (fun η hη =>
    ?_) is_open_period_locus
    ⟨ξ, show is_period_matrix (exists_pos_period_on M ξ) from hξ.symm ▸ one⟩ fun η hη t => orbit_approximation_add hη (by
      simp)
  convert has_fourier_expansion_2.aeval (theta_series_periodic_transform hM) G η hη using 1
  exact (h _ ⟨_, hη, 1, one_ne_zero, (one_smul _ _).symm⟩).symm

private theorem relation_coefficient_eq_phase_pow (b : paired_residue_indices (Fin g) M) :
    complex_relation_coefficient b = complex_phase (1 / M ^ 2) ^ ∑ i, (b.1 i : ℕ) * (b.2 i : ℕ) := by
  rw [complex_relation_coefficient, complex_phase, complex_phase, ← Complex.exp_nat_mul, mul_left_comm, dotProduct, Nat.cast_sum,
    Finset.sum_mul]
  refine congrArg (fun s => Complex.exp (_ * s)) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [complexify_vector_1, residue_period_coordinates]
  push_cast
  ring

private theorem is_primitive_root_complex_phase (hM : M ≠ 0) :
    IsPrimitiveRoot (complex_phase (1 / M ^ 2)) (2 * M ^ 2) := by
  convert Complex.isPrimitiveRoot_exp (2 * M ^ 2) (by positivity) using 1
  rw [complex_phase]
  push_cast
  ring_nf

private theorem eval_sum_eq_zero_iff_dot_product_zero (hL : matrix_dimension_bound_1 g ≤ M) (h₄ : 4 ∣ M) {D : ℕ} (c : (Fin D →
    paired_residue_indices (Fin g) M) → ℂ) :
    (∀ q ∈ residue_function_set g M, eval q (∑ μ, C (c μ) * ∏ j, X (μ j)) = 0) ↔
      ∀ d, c ⬝ᵥ augmented_coordinate_array (t := matrix_size_bound_7 g M ^ 3 * D) (complex_phase (1 / M ^ 2)) d = 0 := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hL).ne'
  have sq : complex_phase (1 / M ^ 2) ^ 2 = complex_phase (2 / M ^ 2) := by
    rw [sq, ← complex_phase_add, ← add_div, one_add_one_eq_two]
  have coeff : ∀ (d) (n : Sym2 (Fin g) →₀ ℕ), (∀ i j, n s(i, j) = d i j) →
      c ⬝ᵥ augmented_coordinate_array (t := matrix_size_bound_7 g M ^ 3 * D) (complex_phase (1 / M ^ 2)) d = MvPowerSeries.coeff
        n
        (aeval (theta_power_series M (complex_phase (2 / M ^ 2))) (∑ μ, C (c μ) * ∏ j,
          X (μ j) : MvPolynomial _ ℂ)) := fun d n h => by
    simp only [dotProduct, map_sum, map_mul, map_prod, aeval_C, aeval_X,
      MvPowerSeries.algebraMap_apply,
      MvPowerSeries.coeff_C_mul,
        augmentation_eq_theta_coeff _ hM (is_primitive_root_complex_phase hM).pow_eq_one h, sq,
      Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨fun h d => ?_, fun h => (polynomial_lifting_condition_holds_1 g M hL h₄ D _ ?_).2 fun n hn => ?_⟩
  · by_cases hd : ∀ i j, d i j = d j i
    · rw [coeff d (Finsupp.equivFunOnFinite.symm (Sym2.lift ⟨fun i j => d i j, fun i j =>
        congrArg _ (hd i j)⟩))
        fun _ _ => rfl, theta_aeval_zero_of_vanishing hM h, map_zero]
    · obtain ⟨i, j, hd⟩ := by simpa only [not_forall] using hd
      simp only [dotProduct, augmentation_zero_of_asymmetric _ hd, mul_zero, sum_const_zero]
  · exact IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
  · rw [← coeff (fun i j => ⟨n s(i, j), Nat.lt_succ_of_le ((Finsupp.le_degree _ _).trans hn)⟩) n
      fun _ _ => rfl, h]

theorem finite_matrix_condition_iff_theta (hL : matrix_dimension_bound_1 g ≤ M) (h₄ : 4 ∣ M) {e : R →+* ℂ} (he : Function.Injective e)
    (hζ : e ζ = complex_phase (1 / M ^ 2)) : finite_matrix_family_condition_2 ζ y ↔ ∃ Ω, is_period_matrix Ω ∧ ∃ κ : ℂ, κ ≠ 0 ∧
      theta_coefficient M Ω = κ • (e ∘ y) := by
  classical
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hL).ne'
  have prim := is_primitive_root_complex_phase hM
  have ne (b : paired_residue_indices (Fin g) M) : complex_relation_coefficient b ≠ 0 := complex_phase_ne_zero _
  have cone : (∃ Ω, is_period_matrix Ω ∧ ∃ κ : ℂ, κ ≠ 0 ∧ theta_coefficient M Ω = κ • (e ∘ y)) ↔
      (fun b => complex_relation_coefficient b * e (y b)) ∈ residue_function_set g M := by
    refine exists_congr fun Ω => and_congr_right fun h => ⟨fun ⟨κ, infinite_place_bounds_1, k⟩ => ⟨κ⁻¹, inv_ne_zero infinite_place_bounds_1,
      funext fun b => ?_⟩,
      fun ⟨κ, infinite_place_bounds_1, k⟩ => ⟨κ⁻¹, inv_ne_zero infinite_place_bounds_1, funext fun b => mul_left_cancel₀ (ne b) ?_⟩⟩
    · rw [Pi.smul_apply, theta_value_factorization h.1,
        show theta_value_1 Ω (residue_period_coordinates b) = κ * e (y b) from congrFun k b,
        smul_eq_mul, mul_left_comm, inv_mul_cancel_left₀ infinite_place_bounds_1]
    · rw [theta_coefficient, ← theta_value_factorization h.1, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        Function.comp,
        congrFun k b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ infinite_place_bounds_1]
  rw [cone, polynomial_reduction_property_3 g M hL h₄, ← finite_matrix_condition_map_iff he, hζ, finite_matrix_family_condition_2, exists_character_iff hM h₄,
    rank_eq_iff_mem_span,
    mem_span_iff_annihilator, and_iff_right ⟨prim.pow_eq_one, fun j hj =>
      prim.pow_ne_one_of_pos_of_lt (mem_Ioo.1 hj).1.ne' (mem_Ioo.1 hj).2⟩]
  refine and_congr (by simp [ne]) ⟨fun h G hG rel => ?_, fun h c hc => ?_⟩
  · obtain ⟨c, rfl⟩ := plane_point_data.exists_fourier_family _ G hG
    simpa [dotProduct, relation_coefficient_eq_phase_pow] using h c ((eval_sum_eq_zero_iff_dot_product_zero hL h₄ c).1 rel)
  · simpa [dotProduct, relation_coefficient_eq_phase_pow] using h _ (IsHomogeneous.sum _ _ _ fun μ _ =>
      IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _)
      ((eval_sum_eq_zero_iff_dot_product_zero hL h₄ c).2 hc)

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
