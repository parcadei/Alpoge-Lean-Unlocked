import P.TorsionPhaseScaleComparison_M39785
import P.ThetaPhaseNormEqOne_M05962
import P.MemMatrixLatticeIff_M96372
import P.Eval2PderivSumSmulMap_M87860
import P.ExistsBoundedLocalIdealExpansion_M16529

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

def stage_size_1 (s g L i : ℕ) : ℕ := L / s ^ g / s ^ i % s

def stage_degree (s g L i : ℕ) : ℕ := L % s ^ g / s ^ i % s

def polynomial_complexity_bound (s g : ℕ) (f f' : ℕ → ℕ) : ℕ :=
  ((List.range g).map fun i => f' i * s ^ i).sum + s ^ g * ((List.range g).map fun i =>
    f i * s ^ i).sum

def integral_weight_bound (g N M : ℕ) {R : Type} [CommRing R] (ζ : R) (W : ℕ → ℕ → R) (L B : ℕ) : Prop :=
  let u := fun i => M / N * stage_size_1 N g B i
  let u' := fun i => M / N * stage_degree N g B i
  let l := stage_size_1 (N * M) g L
  let l' := stage_degree (N * M) g L
  W L B * ζ ^ ((List.range g).map fun i =>
    u' i * l i + M * ((l i + u i) / M * ((l' i + u' i) % M))).sum =
    ζ ^ ((List.range g).map fun i => u i * l' i + M ^ 2 * ((l i + u i) / M * ((l' i + u' i) / M)) +
      M * ((l' i + u' i) / M * ((l i + u i) % M))).sum *
        W (polynomial_complexity_bound (N * M) g (fun i => (l i + u i) % M) fun i => (l' i + u' i) % M) 0

variable {g N M s : ℕ}

private theorem list_range_sum_eq_finset_sum_3 (f : ℕ → ℕ) : ((List.range g).map f).sum = ∑ i : Fin g, f i :=
  Finset.sum_range f

theorem relation_index_spec (b : paired_residue_indices (Fin g) s) (i : Fin g) :
    stage_size_1 s g (relation_index_1 b) i = b.1 i ∧
      stage_degree s g (relation_index_1 b) i = b.2 i :=
  ⟨congrArg (fun c : paired_residue_indices (Fin g) s =>
    (c.1 i : ℕ)) ((operator_compatibility.ideal_basis_index_equiv g s).symm_apply_apply b),
    congrArg (fun c : paired_residue_indices (Fin g) s =>
      (c.2 i : ℕ)) ((operator_compatibility.ideal_basis_index_equiv g s).symm_apply_apply b)⟩

theorem complexity_eq_relation_index {f f' : ℕ → ℕ} (b : paired_residue_indices (Fin g) s) (h : ∀ i : Fin g, f i = b.1 i ∧
    f' i = b.2 i) :
    polynomial_complexity_bound s g f f' = relation_index_1 b := by
  simp [polynomial_complexity_bound, list_range_sum_eq_finset_sum_3, relation_index_1, h]

theorem theta_relation_of_dvd_level [NeZero M] (hM : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : is_period_matrix Ω)
    {W : ℕ → ℕ → ℂ}
    (distance_sq_extrapolation_bound : ∀ r : paired_residue_indices (Fin g) M,
      theta_coefficient M Ω r = W (polynomial_complexity_bound (N * M) g (stage_size_1 M g (relation_index_1 r))
      (stage_degree M g (relation_index_1 r))) 0) (l : paired_residue_indices (Fin g) (N * M))
        (b : paired_residue_indices (Fin g) N) :
    integral_weight_bound g N M (complex_phase (1 / M ^ 2)) W (relation_index_1 l) (relation_index_1 b) ↔
      exi_109 N Ω (torsion_card_le_degree_pow M (integer_series_to_laurent l)) b = W (relation_index_1 l)
        (relation_index_1 b) := by
  obtain ⟨j, hj⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (hj ▸ NeZero.ne M)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have M₁ : (M : ℝ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have d : M / N = j := by rw [hj, Nat.mul_div_cancel_left _ N₀.bot_lt]
  let r : paired_residue_indices (Fin g) M :=
    (fun i => Fin.ofNat M (l.1 i + j * b.1 i), fun i => Fin.ofNat M (l.2 i + j * b.2 i))
  let q : (Fin g → ℤ) × (Fin g → ℤ) :=
    (fun i => ((l.1 i + j * b.1 i) / M : ℕ), fun i => ((l.2 i + j * b.2 i) / M : ℕ))
  have exists_valuation_extension_adjoin (c : ℕ) : (c : ℝ) / N = j * c / M := by
    rw [div_eq_div_iff N₁ M₁, hj]
    push_cast
    ring
  have one (a c : ℕ) :
    (M : ℝ)⁻¹ * ((a : ℤ) : ℝ) + c / N = ((a + j * c) % M : ℕ) / M +
    (((a + j * c) / M : ℕ) : ℤ) := by
    have : (((a + j * c) % M : ℕ) : ℝ) + M * ((a + j * c) / M : ℕ) = a + j * c := by
      exact_mod_cast Nat.mod_add_div _ M
    rw [exists_valuation_extension_adjoin, Int.cast_natCast, Int.cast_natCast]
    field_simp
    linarith
  have e : torsion_card_le_degree_pow M (integer_series_to_laurent l) + residue_period_coordinates b = residue_period_coordinates r + period_lattice_vector
    q := Prod.ext (funext fun i => one _ _) (funext fun i => one _ _)
  have power (n : ℕ) (t : ℂ) : complex_phase t ^ n = complex_phase (n * t) := by
    rw [complex_phase, complex_phase, ← Complex.exp_nat_mul, mul_left_comm]
  have col := distance_sq_extrapolation_bound r
  simp only [polynomial_complexity_bound, list_range_sum_eq_finset_sum_3, relation_index_spec] at col
  simp only [integral_weight_bound, polynomial_complexity_bound, list_range_sum_eq_finset_sum_3, relation_index_spec, d]
  erw [← col]
  rw [eq_comm, ← div_eq_iff (pow_ne_zero _ (complex_phase_ne_zero _))]
  refine iff_of_eq (congrArg (· = _) ?_)
  rw [div_eq_iff (pow_ne_zero _ (complex_phase_ne_zero _)), period_coordinate_eval_eq h, stable_of_integral_pairing, e,
    theta_period_translation_2 h, ← complex_phase_eq_neg_one_pow, ← complex_phase_add, ← mul_assoc,
    ← complex_phase_add, mul_right_comm, power, power, ← complex_phase_add, theta_coefficient]
  congr 2
  simp only [real_pairing, dotProduct, residue_period_coordinates, exists_valuation_extension_adjoin, torsion_card_le_degree_pow, period_lattice_vector,
    integer_series_to_laurent, q, r, Fin.val_ofNat, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, Int.cast_natCast, Nat.cast_sum, Int.cast_sum, Int.cast_mul,
      Complex.ofReal_sub,
    Complex.ofReal_sum, Complex.ofReal_one, one_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize (l.1 i + j * b.1 i) / M = a, (l.2 i + j * b.2 i) / M = a', (l.1 i + j * b.1 i) % M = c,
    (l.2 i + j * b.2 i) % M = c'
  push_cast
  field_simp
  ring

theorem primitive_root_iff_exists_embedding [NeZero M] {ζ : base_field} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : base_field →+* ℂ, e ζ = complex_phase (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (complex_phase (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [complex_phase]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ base_field := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ :=
    (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Polynomial

theorem paired_bound_of_eight_dvd {L : padic_galois_group} [NumberField L] {e E g} (X : AlgebraicThetaData L e E (Fin g))
    {p : ℕ} [Fact p.Prime] {ε : rational_alg_closure →+* PadicAlgCl p} (t : p ≠ 2)
    {r : ℕ} (r₀ : r ≠ 0) (h_arg_11392 : 8 ∣ r) (u : operator_compatibility.padic_residue_pair_condition ε fun b : paired_residue_indices (Fin g) r =>
      X.θ (matrix_parameter_of_residues b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : matrix_parameter_space (Fin g) → F),
      operator_compatibility.QuarticThetaRelations E' θ' ∧
      matrix_parameter_function_condition 2 θ' ∧ rational_coordinate_condition_2 E' ∧ ∀ τ q, q ≠ 0 → is_frobenius_lift_1 ε q τ.1 →
        quotient_action_bound X.Φ τ 32 → ∀ a a' : matrix_parameter_space (Fin g), X.Φ τ a = a' →
        ∃ c, ∀ b, residue_matrix_weight 4 E' θ' a b ^ q = c * residue_matrix_weight 4 E' θ' a' b := by
  have h := operator_compatibility.quartic_relations_of_theta_realization X.dyadic_quadratic_valuation_bound
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := exists_residue_representation ε
  obtain ⟨m, ϑ, m0, hθ, exists_integral_regular_representation⟩ := operator_compatibility.reduced_theta_nonvanishing hR hρ t h h_arg_11392 r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (operator_compatibility.theta_phase_norm_eq_one h s).le⟩
  have k := operator_compatibility.quartic_theta_relations_of_rescaling ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := operator_compatibility.two_ne_zero_3 (F := F) t
  have s := k.theta_bound_of_nonvanishing t' h_arg_11392 r₀ exists_integral_regular_representation
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : operator_compatibility.QuarticThetaRelations (fun s => ε (E s)) fun a => ε (ϑ a) :=
    operator_compatibility.quartic_theta_relations_of_rescaling (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : paired_residue_indices (Fin g) 4, ε (ϑ (a + matrix_parameter_of_residues b)) ≠ 0 := by
    obtain ⟨b, o⟩ :=
      Function.ne_iff.1 (X.dyadic_quadratic_valuation_bound.sg.theta_period_value_ne_zero (m := 4) (by
        decide) four_ne_zero (geometric_differential ((4 : ℚ)⁻¹ • a)))
    rw [dedekind_domain_field_condition_2.theta_period_eq_scaled_residue X.dyadic_quadratic_valuation_bound, residue_matrix_weight, show 4 • (4 : ℚ)⁻¹ • a = a by
      module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := operator_compatibility.theta_regularity_of_nonvanishing_translates k t' s fun a => by
    obtain ⟨b, o⟩ :=
      operator_compatibility.exists_unit_theta_translate k' two (operator_compatibility.theta_phase_norm_eq_one h) (fun a =>
      (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun m hm => ?_, fun τ q q₀ f fx a a' u => ?_⟩
  · have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have p1 : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_
        (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.dyadic_quadratic_valuation_bound.ex, complex_phase]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic m ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : matrix_parameter_space (Fin g) → paired_residue_indices (Fin g) 4 → R,
      (∀ a b, residue_matrix_weight 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b,
        residue_matrix_weight 4 E X.θ a b = m * x a b :=
    ⟨fun a b => w (matrix_parameter_pairing (matrix_parameter_of_residues b) (4 • a)) * ϑ (4 • a + matrix_parameter_of_residues b),
      fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [residue_matrix_weight, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := operator_compatibility.exists_scalar_galois_residue_weight X fx u
  simp only [v]
  refine (operator_compatibility.residue_powers_proportional hR hρ q₀ f (κ := y * m / τ.1 m) (fun b => ?_) (by
    simpa only [v] using operator_compatibility.exists_residue_matrix_weight_ne_zero k s' a)
    (by simpa only [v] using operator_compatibility.exists_residue_matrix_weight_ne_zero k s' a')).imp fun _ => And.right
  have := hy b
  rw [v', v', map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero τ.1).2 m0), mul_comm, this, mul_assoc]

variable {L : padic_galois_group} [NumberField L] {e : rational_alg_closure →+* ℂ} {E : ℚ →
    rational_alg_closure} {g p : ℕ} (X : AlgebraicThetaData L e E (Fin g)) [Fact p.Prime]
  {ε : rational_alg_closure →+* PadicAlgCl p} (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (h_arg_11392 : 8 ∣ r)
include t r₀ h_arg_11392

theorem quotient_action_bound_of_not_dvd (u : operator_compatibility.padic_residue_pair_condition ε fun b : paired_residue_indices (Fin g) r =>
    X.θ (matrix_parameter_of_residues b)) {τ} (f : is_frobenius_lift_1 ε 1 τ.1)
    (fx : quotient_action_bound X.Φ τ 32) {N} (n : ¬ p ∣ N) : quotient_action_bound X.Φ τ N := fun y o => by
  obtain ⟨F, _, _, E, θ, h, s, prim, k⟩ := paired_bound_of_eight_dvd X t r₀ h_arg_11392 u
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, w⟩ := k τ 1 one_ne_zero f fx a a' e.symm
  exact e.symm.trans (operator_compatibility.residue_weight_injective_mod_lattice h (operator_compatibility.two_ne_zero_3 t) s
    prim (mt (CharP.cast_eq_zero_iff F p N).1 n) (by
    rw [e, smul_sub, ← map_nsmul, o, map_zero, sub_zero]) (funext fun b =>
      (pow_one _).symm.trans (w b))).symm

theorem theta_residue_prime_condition (u : ∀ τ : number_field_extension_data_1 L, is_frobenius_lift_1 ε 1 τ.1 → ∀ j,
    quotient_action_bound X.Φ τ (2 ^ j)) :
    operator_compatibility.padic_residue_pair_condition ε fun b : paired_residue_indices (Fin g) r => X.θ (matrix_parameter_of_residues b) := fun c => by
  obtain ⟨a, -, z, m⟩ :=
    exists_nonvanishing_theta_half_period X.measure_estimate_of_continuous_graph X.dyadic_quadratic_valuation_bound (fun d =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d)) ε u
  obtain ⟨b, hb, q⟩ := (m (matrix_parameter_of_residues c)).2
  obtain ⟨d, hd⟩ := exists_residue_pair_mod_lattice r₀ (c := matrix_parameter_of_residues c + b) (by
    rw [smul_add]
    exact add_mem (nsmul_residue_mem_lattice r₀ c) (prime_lattice_smul_transfer
      (.trans (by decide) h_arg_11392) hb))
  have := (operator_compatibility.quartic_relations_of_theta_realization X.dyadic_quadratic_valuation_bound).affine_map_intertwines.eve_101 (matrix_parameter_of_residues d) _ hd
  rw [add_sub_cancel] at this
  rw [this, map_mul, norm_mul,
    operator_compatibility.theta_phase_norm_eq_one (operator_compatibility.quartic_relations_of_theta_realization X.dyadic_quadratic_valuation_bound), one_mul] at q
  refine ⟨d, ?_, fun o => z (by simpa [o] using q.symm), fun d' => q ▸ (m _).1⟩
  convert sub_mem (prime_lattice_smul_transfer (by
    decide : 2 ∣ 4) hb) (nsmul_mem hd 4) using 1
  module

end NumberFieldEmbeddings_1

end
