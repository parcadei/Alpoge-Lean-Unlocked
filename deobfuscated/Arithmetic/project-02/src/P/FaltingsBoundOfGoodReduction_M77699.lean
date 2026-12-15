import P.TorsionActionOfFiniteStabilizer_M17213
import P.ComputableTowerConstant_M25363
import P.ExistsNormalizedGenericPoint_M31616

section

open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Module
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K M L : padic_galois_group} [NumberField K] [NumberField M] [NumberField L] {A : ProperIntegralVariety K}
    {e : rational_alg_closure →+* ℂ}
  {ε : ℚ → rational_alg_closure} {g l : ℕ} {X : AlgebraicThetaData M e ε (Fin g)}
    {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space (Fin g)}

theorem PeriodMatrixCompatibility.lifted_constraint_subspace (z : PeriodMatrixCompatibility X π W φ l) (le : K ≤ L) (f : ∀ γ : number_field_extension_data_1 L,
    matrix_embedding_compatibility ε π φ (exists_algebraically_closed_lift le γ)) :
    ∃ Y : AlgebraicThetaData L e ε n, Y.Ω = W ∧ (∀ γ (a a' : matrix_parameter_space n),
      (∀ i, exists_algebraically_closed_lift le γ • π (φ i a) = π (φ i a')) → Y.Φ γ a = a') ∧
      ∀ m, place_action_condition (fun (γ : number_field_extension_data_1 K) (P : weierstrass_representation_space A) => γ • P) m →
        place_action_condition (fun γ => Y.Φ γ) m := by
  classical
  obtain ⟨c, θ, dyadic_quadratic_valuation_bound, law⟩ := z.exists_equivariant_lattice_map
  let w : number_field_extension_data_1 L →* AddMonoid.End (weierstrass_representation_space A) :=
    (DistribMulAction.toAddMonoidEnd (number_field_extension_data_1 K) (weierstrass_representation_space A)).comp (exists_algebraically_closed_lift le)
  let ρ : ι → matrix_parameter_space n →+ weierstrass_representation_space A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, is_compatible_lie_extension, hN⟩ := exists_nonzero_smul_mem_matrix_set a
    obtain ⟨U, -, u⟩ := law _ (f γ) N is_compatible_lie_extension
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ prime_matrix_lattice n := z.low
  have up : ∀ a ∈ prime_matrix_lattice n, ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := exists_equivariant_lattice_map_1 w ρ (prime_matrix_lattice n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, exists_monic_division_degree_bound⟩ := exists_coprime_mul_pow_divisible (r := 2) l z.iso.ne
  have fx : ∀ γ : number_field_extension_data_1 L, (∀ (j : ℕ) (P : weierstrass_representation_space A), 2 ^ j • P = 0 →
    exists_algebraically_closed_lift le γ • P = P) →
      ∀ j, quotient_action_bound Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_odd_and_two_power_torsion (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := exists_monic_division_degree_bound
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have measure_estimate_of_continuous_graph : AlgebraicPeriodLaws ε θ Φ := by
    refine theta_action_of_fixed_torsion dyadic_quadratic_valuation_bound ⟨fun γ N is_compatible_lie_extension => ?_, fun N is_compatible_lie_extension => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N is_compatible_lie_extension
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : paired_residue_indices n N × ι =>
        exists_finite_point_stabilizer_support (ρ x.2 (matrix_parameter_of_residues x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := exists_residue_pair_mod_lattice is_compatible_lie_extension hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (exists_algebraically_closed_lift le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.definable_vector_combination.exists_level_fixing_two_primary_torsion.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, measure_estimate_of_continuous_graph, dyadic_quadratic_valuation_bound⟩, rfl, hΦ, fun m u p _ i γ lt fr N y nd hy => ?_⟩
  have pp : p.Prime := Fact.out
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : matrix_parameter_space n ⧸ prime_matrix_lattice n) = x • (p ^ s • a : matrix_parameter_space n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u p i (exists_algebraically_closed_lift le γ) lt fr (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace ExplicitBounds_1.IdealMatrices

open Matrix Module NumberField

theorem frobenius_family_bound {K M : padic_galois_group} [NumberField K] [NumberField M]
    {A : AbelianVariety_2 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : faltings_bound A ≤ n) (hR : R ≠ 0) (h_loc_5131 : R ≤ n) (h_arg_5030 : 8 ∣ R)
    {S : Finset (faltings_base_field K)} (good : ∀ w ∉ S, padic_embedding_condition A w) {e ε} {X : AlgebraicThetaData M e ε
      (Fin (faltings_bound A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : dedekind_domain_field_condition_2.PeriodMatrixCompatibility (A := dedekind_domain_field_condition_2.proper_model A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0)
      (hmn : m ≤ n)
    (lift : ∀ γ : number_field_extension_data_1 K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : weierstrass_representation_space (dedekind_domain_field_condition_2.proper_model A), (8 * m) • P = 0 → γ • P = P) →
        dedekind_domain_field_condition_2.matrix_embedding_compatibility ε π φ γ) :
    ∃ (L : padic_galois_group) (_ : NumberField L) (y : NumberFieldEmbeddings_1.AlgebraicPeriodData g R L), y.Ω = W ∧
      finrank ℚ L ≤ number_field_degree_bound n ∧
      K ≤ L ∧ ∀ w ∉ S, ¬ base_field_order_condition w (number_field_degree_bound n).factorial → ∀ γ, faltings_field_condition w γ → ∀ x ∈ L,
        γ.1 x = x := by
  have hε := X.dyadic_quadratic_valuation_bound.ex
  have hR' : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR
  have bounded_field_representation_one : ε (1 / R ^ 2) ^ (2 * R ^ 2) = 1 := e.injective (by
    rw [map_pow, hε, map_one, complex_phase, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    field_simp)
  have height : ε (1 / 8) = ε (1 / R ^ 2) ^ (R * (R / 8)) := e.injective (by
    rw [map_pow, hε, hε, complex_phase, complex_phase, ← Complex.exp_nat_mul, Nat.cast_mul,
      Nat.cast_div_charZero h_arg_5030]
    congr 1
    push_cast
    field_simp)
  have hN : 2 * R ^ 2 ≠ 0 := by positivity
  have h_le_7275 : 2 * R ^ 2 ≤ 2 * n ^ 2 := by gcongr
  obtain ⟨K₁, _, le₁, hζ, log_106, h_loc_20612⟩ := exi_133 (K := K) hN bounded_field_representation_one
  have h_loc_9582 : 8 * m ≠ 0 := by omega
  have fin := finite_nsmul_kernel arithmetic_geometry_principle_1
    (dedekind_domain_field_condition_2.proper_model A) h_loc_9582
  obtain ⟨K₂, _, le₂, logarithmic_constant_1, h_loc_16716⟩ := torsion_action_of_finite_stabilizer
    ((DistribMulAction.toAddMonoidEnd (number_field_extension_data_1 K) (weierstrass_representation_space (dedekind_domain_field_condition_2.proper_model A))).comp
      (exists_algebraically_closed_lift le₁)) fin
    ((arithmetic_geometry_principle_1 _ (dedekind_domain_field_condition_2.proper_model A) _ h_loc_9582).2.le.trans
      ((Nat.pow_le_pow_right h_loc_9582.bot_lt
      (Nat.mul_le_mul_left 2 hA)).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hmn) _)))
    ((exists_finite_fixing_set fin).imp fun S k γ => k (exists_algebraically_closed_lift le₁ γ))
  obtain ⟨Y, rfl, hY⟩ := exists_prime_of_period_matrix_compatibility z (le₁.trans le₂) fun γ =>
    lift _ (γ.2 _ (le₂ (by rw [height]; exact pow_mem hζ _))) ((h_loc_16716 (exists_algebraically_closed_lift le₂ γ)).1 γ.2)
  obtain ⟨L, _, h_loc_13081, h_arg_14606, h_le_2282⟩ :=
    torsion_action_of_finite_stabilizer Y.Φ (lattice_torsion_card_le hN).1
    (((lattice_torsion_card_le hN).2.trans (Nat.pow_le_pow_right hN.bot_lt
    (Nat.mul_le_mul_left 2 hg))).trans (Nat.pow_le_pow_left h_le_7275 _)) (Y.measure_estimate_of_continuous_graph.cont _ hN)
  have mem (b : paired_residue_indices (Fin g) R) : Y.θ (matrix_parameter_of_residues b) ∈ L :=
    mem_of_fixed_by_galois fun γ =>
    galois_fixes_theta_of_torsion Y.measure_estimate_of_continuous_graph (g := exists_algebraically_closed_lift h_loc_13081 γ) hR ((h_le_2282 _).1 γ.2)
      (nsmul_residue_mem_lattice hR b)
  have deg : finrank ℚ L ≤ number_field_degree_bound n := (h_arg_14606.trans (Nat.mul_le_mul_left _ (logarithmic_constant_1.trans
    (Nat.mul_le_mul_left _ (log_106.trans (Nat.mul_le_mul hK h_le_7275)))))).trans (Nat.le_add_right _ n)
  have hn : n ≤ number_field_degree_bound n := Nat.le_add_left n _
  generalize number_field_degree_bound n = D at deg hn
  refine ⟨L, inferInstance, ⟨Y.Ω, e.comp (algebraMap _ _), fun b => ⟨_, mem b⟩, z.sg,
    ⟨⟨_, h_loc_13081 (le₂ hζ)⟩, (hε _).trans (by
      simp)⟩, Y.c, (exists_nonzero_residue_sum Y.dyadic_quadratic_valuation_bound 0).elim fun _ => left_ne_zero_of_mul,
    funext fun b => ?_⟩, rfl, deg,
    (le₁.trans le₂).trans h_loc_13081, fun w hw hf γ h => ?_⟩
  · rw [NumberFieldEmbeddings_1.theta_coefficient, show residue_period_coordinates b = geometric_differential (matrix_parameter_of_residues b) by
      ext <;> simp [residue_period_coordinates, geometric_differential, matrix_parameter_of_residues], Y.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing]
    rfl
  obtain ⟨F, h⟩ := h
  let E : PadicClosureEmbedding w := ⟨F.p, F.e, F.above⟩
  have hp := E.prime.out
  have h_loc_15676 {a : ℕ} (ha : a ≠ 0) (han : a ≤ n) : ¬ E.p ∣ a := fun c => hf ((E.prime_condition_iff_dvd _).2
    (Int.natCast_dvd_natCast.2 (c.trans (Nat.dvd_factorial ha.bot_lt (han.trans hn)))))
  have h_loc_18163 := h_loc_15676 hR h_loc_5131
  have h_loc_6042 : ¬ E.p ∣ 2 * R ^ 2 := fun c => h_loc_18163 ((hp.dvd_mul.1 c).elim
    (fun c => c.trans (.trans (by norm_num) h_arg_5030)) hp.dvd_of_dvd_pow)
  have h_loc_17015 {a : ℕ} (c : place_exponent_condition w a) : E.p ∣ a :=
    Int.natCast_dvd_natCast.1 ((E.prime_condition_iff_dvd _).1 c)
  have exists_intertwining_endomorphism (a : ℕ) (P : weierstrass_representation_space (dedekind_domain_field_condition_2.proper_model A)) (c : ¬ E.p ∣ a) :
    a • P = 0 → (⟨γ.1, γ.2⟩ : number_field_extension_data_1 K) • P = P :=
    good w hw γ ⟨F, h⟩ a P (mt h_loc_17015 c)
  have h₁ := h_loc_20612 γ (galois_fixes_root_of_unity E (mt h_loc_17015 h_loc_6042) h bounded_field_representation_one)
  have h₂ := (h_loc_16716 ⟨γ.1, h₁⟩).2 fun P => exists_intertwining_endomorphism _ P fun c =>
    (hp.dvd_mul.1 c).elim (fun c => h_loc_18163 (c.trans h_arg_5030)) (h_loc_15676 hm hmn)
  exact (h_le_2282 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ hp exists_intertwining_endomorphism _ h_loc_6042)

theorem faltings_bound_of_good_reduction {K M : padic_galois_group} [NumberField K] [NumberField M]
    {A : AbelianVariety_2 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : faltings_bound A ≤ n) (hR : R ≠ 0) (h_loc_5131 : R ≤ n) (h_arg_5030 : 8 ∣ R)
    {S : Finset (faltings_base_field K)} (good : ∀ w ∉ S, padic_embedding_condition A w) {e ε} {X : AlgebraicThetaData M e ε
      (Fin (faltings_bound A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : dedekind_domain_field_condition_2.PeriodMatrixCompatibility (A := dedekind_domain_field_condition_2.proper_model A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0)
      (hmn : m ≤ n)
    (lift : ∀ γ : number_field_extension_data_1 K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : weierstrass_representation_space (dedekind_domain_field_condition_2.proper_model A), (8 * m) • P = 0 → γ • P = P) →
        dedekind_domain_field_condition_2.matrix_embedding_compatibility ε π φ γ) :
    ∃ (L : padic_galois_group) (_ : NumberField L) (y : NumberFieldEmbeddings_1.AlgebraicPeriodData g R L), y.Ω = W ∧
      finrank ℚ L ≤ number_field_degree_bound n ∧
      Real.log |(discr L : ℝ)| ≤ towerConst_1 (number_field_degree_bound n) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) := by
  obtain ⟨L, _, y, h₁, h₂, -, h₃⟩ :=
    frobenius_family_bound hK hA hR h_loc_5131 h_arg_5030 good z hg hm hmn lift
  exact ⟨L, _, y, h₁, h₂, log_discriminant_tower_bound h₂ S h₃⟩

end ExplicitBounds_1.IdealMatrices

end
