module

public import P.MeasureFinsetUnionLeSum_M09482
public import P.ZmodPairMapApply_M29121

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.NumberFieldResidues_2.ResidueFieldReduction_1
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

def normalized_inverse_data_of_eval : ℕ := ∑ k ∈ Finset.range G.n, (G.q₀ : ℕ) ^ ((2 * G.e - 1) * k)

def minpoly_eq_of_monic_irreducible : ℕ := 2 * G.e * G.n - G.n

theorem scale_error_le_fourth_pow : G.n ≤ 2 * G.e * G.n := by
  have := G.one_le_exponent
  nlinarith

theorem local_evaluation_eq_of_invertible (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) :
    G.loc_100 = (((G.q₀ : ℕ) ^ G.n * normalized_inverse_data_of_eval G : ℕ) : 𝓞 L) := by
  unfold IntegralBasisPrimeParameters.loc_100 IntegralBasisPrimeParameters.scaled_coordinate_measure normalized_inverse_data_of_eval
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  simp only [hπ, Finset.prod_const, Nat.card_Ico]
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  have h1 : (2 * G.e - 1) * k = 2 * G.e * k - k := by rw [Nat.sub_mul, one_mul]
  have h2 : k ≤ 2 * G.e * k := by have := G.one_le_exponent; nlinarith
  rw [h1]
  generalize 2 * G.e * k = A at *
  omega

theorem normalized_inverse_coprime (hn : 0 < G.n) : Nat.Coprime (normalized_inverse_data_of_eval G) (G.q₀ : ℕ) := by
  unfold normalized_inverse_data_of_eval
  obtain ⟨n', hn'⟩ : ∃ n', G.n = n' + 1 := ⟨G.n - 1, by omega⟩
  rw [hn', Finset.sum_range_succ', mul_zero, pow_zero]
  have hd : ∀ k ∈ Finset.range n', (G.q₀ : ℕ) ∣ (G.q₀ : ℕ) ^ ((2 * G.e - 1) * (k + 1)) := fun k _ => by
    have : 1 ≤ (2 * G.e - 1) * (k + 1) := by
      have := G.one_le_exponent
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    exact dvd_pow_self _ (by omega)
  obtain ⟨Y, hY⟩ := Finset.dvd_sum hd
  rw [hY, add_comm, Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left _

theorem size_eq_prime_power_product : G.S = (G.q₀ : ℕ) ^ G.n * (G.q₀ : ℕ) ^ minpoly_eq_of_monic_irreducible G := by
  unfold IntegralBasisPrimeParameters.S minpoly_eq_of_monic_irreducible
  rw [← pow_add]
  congr 1
  have := scale_error_le_fourth_pow G
  omega

theorem initial_modulus_factorization : G.M 0 = (G.q₀ : ℕ) ^ G.n * ((G.q₀ : ℕ) ^ minpoly_eq_of_monic_irreducible G * G.B₀) := by
  unfold IntegralBasisPrimeParameters.M
  rw [Nat.sub_zero, ← mul_assoc, ← pow_add]
  congr 2
  have := scale_error_le_fourth_pow G
  unfold minpoly_eq_of_monic_irreducible
  omega

theorem modulus_eq_prime_power_mul_base {M' : ℕ} (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') : M' = (G.q₀ : ℕ) ^ minpoly_eq_of_monic_irreducible G * G.B₀ := by
  have h := (initial_modulus_factorization G).symm.trans hM
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos G.q₀.2.pos _) h).symm

def coordinate_level (x : ∀ k : ℕ, mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) (d : D) : ℕ :=
  ∑ k ∈ Finset.range G.n, G.s ^ k * (x k d).val

theorem lam_repr_eq_coordinate_level (ω : characteristic_locus) (d : D) :
    b.repr (NumberFieldResidues.lam G ω) d = (coordinate_level G (fun k => G.X k ω) d : ℤ) := by
  unfold NumberFieldResidues.lam coordinate_level
  rw [map_sum, Nat.cast_sum]
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (G.s : 𝓞 L) ^ k * exists_uniform_adjoint_residual_bound b (G.X k ω) = ((G.s ^ k : ℕ) : ℤ) • exists_uniform_adjoint_residual_bound b (G.X k ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul, repr_lift_apply]
  push_cast
  ring

theorem top_residue_eq_coordinate_add_mul (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (j : ℕ) (ω : characteristic_locus) (d : D) :
    NumberFieldResidues.top G j ω d = ((coordinate_level G (fun k => G.X k ω) d + (G.q₀ : ℕ) ^ G.n * normalized_inverse_data_of_eval G * (G.admissible_parameter_pair j ω d).val +
      G.S * (G.hypersurface_coefficient_family j ω d).val : ℕ) : ZMod (G.M 0)) := by
  unfold NumberFieldResidues.top basis_coordinates_mod
  rw [local_evaluation_eq_of_invertible G hπ]
  have e1 : (((G.q₀ : ℕ) ^ G.n * normalized_inverse_data_of_eval G : ℕ) : 𝓞 L) * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω) =
      (((G.q₀ : ℕ) ^ G.n * normalized_inverse_data_of_eval G : ℕ) : ℤ) • exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  have e2 : (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b (G.hypersurface_coefficient_family j ω) = ((G.S : ℕ) : ℤ) • exists_uniform_adjoint_residual_bound b (G.hypersurface_coefficient_family j ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e1, e2, map_add, map_add, map_zsmul, map_zsmul]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, repr_lift_apply, lam_repr_eq_coordinate_level]
  push_cast
  ring

def assemble_modular_levels (x : ∀ k : ℕ, mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) :
    mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ G.n) :=
  fun d => (coordinate_level G x d : ZMod ((G.q₀ : ℕ) ^ G.n))

def tot_100 (M' : ℕ) (x : ∀ k : ℕ, mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) : mem_of_coordinate_extension D M' :=
  fun d => ((coordinate_level G x d / (G.q₀ : ℕ) ^ G.n : ℕ) : ZMod M')

def lifting_relation_term (M' : ℕ) (r : mem_of_coordinate_extension D G.is_conjugate_at_level) (z : mem_of_coordinate_extension D G.B₀) : mem_of_coordinate_extension D M' :=
  fun d => ((normalized_inverse_data_of_eval G * (r d).val + (G.q₀ : ℕ) ^ minpoly_eq_of_monic_irreducible G * (z d).val : ℕ) : ZMod M')

theorem zmod_mul_mod_add_eq (Q B x w : ℕ) :
    (((x % Q + Q * (w % B)) : ℕ) : ZMod (Q * B)) = ((x % Q + Q * w : ℕ) : ZMod (Q * B)) := by
  have hw := Nat.mod_add_div w B
  conv_rhs => rw [← hw]
  push_cast
  rw [show (Q : ZMod (Q * B)) * ((w % B : ℕ) + (B : ZMod (Q * B)) * ((w / B : ℕ) : ZMod (Q * B))) =
      (Q : ZMod (Q * B)) * ((w % B : ℕ) : ZMod (Q * B)) + ((Q * B : ℕ) : ZMod (Q * B)) * ((w / B : ℕ) : ZMod (Q * B)) by
    push_cast; ring, ZMod.natCast_self, zero_mul, add_zero]

theorem lifting_term_uniform (hn : 0 < G.n) {M' : ℕ} [NeZero M'] (hM' : (G.q₀ : ℕ) ^ minpoly_eq_of_monic_irreducible G * G.B₀ = M')
    {R : characteristic_locus → mem_of_coordinate_extension D G.is_conjugate_at_level} {Z : characteristic_locus → mem_of_coordinate_extension D G.B₀} (h : siegel_uniformization_1 (exi_114 R Z)) :
    siegel_uniformization_1 (fun ω => lifting_relation_term G M' (R ω) (Z ω)) := by
  classical
  obtain ⟨hR, int_109, h_loc_19010⟩ := uniform_pair_iff.mp h
  haveI : NeZero ((G.q₀ : ℕ) ^ minpoly_eq_of_monic_irreducible G) := ⟨pow_ne_zero _ G.q₀.2.ne_zero⟩
  set Q := (G.q₀ : ℕ) ^ minpoly_eq_of_monic_irreducible G with hQ
  have h_loc_20222 := Indep.finite_polynomial_system_estimate int_109 h_loc_19010.symm fun r : mem_of_coordinate_extension D G.is_conjugate_at_level =>
    Equiv.addRight (fun d => ((normalized_inverse_data_of_eval G * (r d).val / Q : ℕ) : ZMod G.B₀))
  have hdvd : Q ∣ G.is_conjugate_at_level := by
    unfold IntegralBasisPrimeParameters.is_conjugate_at_level
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by unfold minpoly_eq_of_monic_irreducible; omega)) _
  have hcop : Nat.Coprime (normalized_inverse_data_of_eval G) Q := (normalized_inverse_coprime G hn).pow_right _
  let u : (ZMod Q)ˣ := ZMod.unitOfCoprime (normalized_inverse_data_of_eval G) hcop
  let φ : mem_of_coordinate_extension D G.is_conjugate_at_level →+ mem_of_coordinate_extension D Q :=
    { toFun := fun r d => (normalized_inverse_data_of_eval G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (r d)
      map_zero' := by funext d; simp
      map_add' := fun r r' => by funext d; simp only [Pi.add_apply, map_add, mul_add] }
  have h_surj_15 : Function.Surjective φ := by
    intro y
    have hs : Function.Surjective (ZMod.castHom hdvd (ZMod Q)) := ZMod.ringHom_surjective _
    refine ⟨fun d => (hs ((u⁻¹ : (ZMod Q)ˣ) * y d)).choose, funext fun d => ?_⟩
    show (normalized_inverse_data_of_eval G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (hs ((u⁻¹ : (ZMod Q)ˣ) * y d)).choose = y d
    rw [(hs _).choose_spec, ← mul_assoc]
    have hu : (u : ZMod Q) = (normalized_inverse_data_of_eval G : ZMod Q) := ZMod.coe_unitOfCoprime _ _
    rw [← hu, Units.mul_inv, one_mul]
  have hlo : siegel_uniformization_1 (fun ω => φ (R ω)) := hR.comp (prime_condition_of_surjective φ h_surj_15)
  have hind : Indep (fun ω => φ (R ω)) (fun ω => Equiv.addRight
      (fun d => ((normalized_inverse_data_of_eval G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) :=
    h_loc_20222.2.symm.mono (fun ω ω' e => congrArg φ e) (FiniteMeasureModels.random_variable_relation_refl _)
  have h_loc_7251 := uniform_pair_iff.mpr ⟨hlo, h_loc_20222.1, hind⟩
  have hu := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_7251 (FiniteResidueRings.coordinate_extension_equiv Q G.B₀ M' hM')
  have heq : (fun ω => lifting_relation_term G M' (R ω) (Z ω)) = fun ω => FiniteResidueRings.coordinate_extension_equiv Q G.B₀ M' hM'
      (φ (R ω), Equiv.addRight (fun d => ((normalized_inverse_data_of_eval G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) := by
    funext ω
    funext d
    rw [FiniteResidueRings.zmod_pair_map_apply]
    dsimp only
    have h1 : φ (R ω) d = ((normalized_inverse_data_of_eval G * (R ω d).val : ℕ) : ZMod Q) := by
      show (normalized_inverse_data_of_eval G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (R ω d) = _
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      push_cast
      ring
    have h2 : (Equiv.addRight (fun d => ((normalized_inverse_data_of_eval G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) d =
        (((Z ω d).val + normalized_inverse_data_of_eval G * (R ω d).val / Q : ℕ) : ZMod G.B₀) := by
      simp only [Equiv.coe_addRight, Pi.add_apply]
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [h1, h2, ZMod.val_natCast, ZMod.val_natCast]
    unfold lifting_relation_term
    subst hM'
    rw [zmod_mul_mod_add_eq]
    simp only [← hQ]
    congr 1
    have h := Nat.mod_add_div (normalized_inverse_data_of_eval G * (R ω d).val) Q
    zify at h ⊢
    linear_combination -h
  rw [heq]
  exact hu

theorem prime_power_dvd_orbit_product (k : ℕ) (hk : k < G.n) : (G.q₀ : ℕ) ^ G.n ∣ G.s ^ k * G.MonotoneOrbitBounds k := by
  unfold IntegralBasisPrimeParameters.s IntegralBasisPrimeParameters.MonotoneOrbitBounds
  rw [← pow_mul, ← mul_assoc, ← pow_add]
  apply Dvd.dvd.mul_right
  apply pow_dvd_pow
  have he := G.one_le_exponent
  have h1 : 2 * G.e * k + 2 * G.e * (G.n - k - 1) = 2 * G.e * (G.n - 1) := by
    rw [← mul_add]
    congr 1
    omega
  have h3 : 2 * (G.n - 1) ≤ 2 * G.e * (G.n - 1) := by nlinarith
  generalize 2 * G.e * k = A at h1 ⊢
  generalize 2 * G.e * (G.n - k - 1) = B at h1 ⊢
  generalize 2 * G.e * (G.n - 1) = C at h1 h3
  omega

def orbit_coordinate_index (x : ∀ k : Fin G.n, mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) (d : D) : ℕ := ∑ k : Fin G.n, G.s ^ (k : ℕ) * (x k d).val

def orbit_coordinate_equiv : (∀ k : Fin G.n, mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) →+
    mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ G.n) × (∀ k : {k : Fin G.n // 1 ≤ k.1}, mem_of_coordinate_extension D (G.MonotoneOrbitBounds k.1)) where
  toFun x := (fun d => (orbit_coordinate_index G x d : ZMod ((G.q₀ : ℕ) ^ G.n)), fun k => x k.1)
  map_zero' := by
    refine Prod.ext (funext fun d => ?_) rfl
    simp [orbit_coordinate_index]
  map_add' x y := by
    refine Prod.ext (funext fun d => ?_) rfl
    simp only [orbit_coordinate_index, Pi.add_apply, Prod.fst_add]
    rw [← Nat.cast_add, ← Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ZMod.val_add]
    have hz : ((G.s ^ (k : ℕ) * G.MonotoneOrbitBounds k : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (prime_power_dvd_orbit_product G k k.2)
    have rational_function_derivation_identity : ((G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.MonotoneOrbitBounds k) +
        G.s ^ (k : ℕ) * G.MonotoneOrbitBounds k * (((x k d).val + (y k d).val) / G.MonotoneOrbitBounds k) : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) =
        ((G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.MonotoneOrbitBounds k) : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) := by
      rw [Nat.cast_add, Nat.cast_mul (G.s ^ (k : ℕ) * G.MonotoneOrbitBounds k), hz, zero_mul, add_zero]
    have rat_func_derivation_identity : G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.MonotoneOrbitBounds k) +
        G.s ^ (k : ℕ) * G.MonotoneOrbitBounds k * (((x k d).val + (y k d).val) / G.MonotoneOrbitBounds k) =
        G.s ^ (k : ℕ) * (x k d).val + G.s ^ (k : ℕ) * (y k d).val := by
      rw [mul_assoc, ← mul_add, Nat.mod_add_div, mul_add]
    rw [← rational_function_derivation_identity, rat_func_derivation_identity, Nat.cast_add]

theorem coordinate_map_surjective_of_pos (hn : 0 < G.n) : Function.Surjective (orbit_coordinate_equiv G) := by
  classical
  haveI : NeZero ((G.q₀ : ℕ) ^ G.n) := ⟨pow_ne_zero _ G.q₀.2.ne_zero⟩
  rintro ⟨e, real_coordinates⟩
  let i0 : Fin G.n := ⟨0, hn⟩
  let com_108 : mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ G.n) := fun d => ∑ k ∈ Finset.univ.erase i0,
    (if h : 1 ≤ k.1 then ((G.s ^ (k : ℕ) * (real_coordinates ⟨k, h⟩ d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) else 0)
  let x : ∀ k : Fin G.n, mem_of_coordinate_extension D (G.MonotoneOrbitBounds k) := fun k =>
    if h : 1 ≤ k.1 then real_coordinates ⟨k, h⟩ else fun d => (((e d - com_108 d).val : ℕ) : ZMod (G.MonotoneOrbitBounds k))
  refine ⟨x, Prod.ext (funext fun d => ?_) (funext fun transfer_of_algebraic_independent_images => ?_)⟩
  · show ((orbit_coordinate_index G x d : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = e d
    unfold orbit_coordinate_index
    rw [Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h0 : ((G.s ^ (i0 : ℕ) * (x i0 d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = e d - com_108 d := by
      have hx0 : x i0 = fun d => (((e d - com_108 d).val : ℕ) : ZMod (G.MonotoneOrbitBounds i0)) := dif_neg (by simp [i0])
      rw [hx0]
      have hlt : (e d - com_108 d).val < G.MonotoneOrbitBounds i0 := lt_of_lt_of_le (ZMod.val_lt _)
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (by simpa [i0] using prime_power_dvd_orbit_product G 0 hn))
      simp only [i0, pow_zero, one_mul]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]
    have hr : ∑ k ∈ Finset.univ.erase i0, ((G.s ^ (k : ℕ) * (x k d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) =
        com_108 d := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have h_loc_12961 : 1 ≤ k.1 := by
        have eva_108 : k ≠ i0 := Finset.ne_of_mem_erase hk
        by_contra h
        apply eva_108
        ext
        simp only [i0]
        omega
      simp only [x, dif_pos h_loc_12961]
    rw [h0, hr, sub_add_cancel]
  · show x transfer_of_algebraic_independent_images.1 = real_coordinates transfer_of_algebraic_independent_images
    simp only [x, dif_pos transfer_of_algebraic_independent_images.2]

theorem assembled_level_coordinate (ω : characteristic_locus) (d : D) : coordinate_level G (fun k => G.X k ω) d = orbit_coordinate_index G (fun k => G.X k ω) d :=
  (Fin.sum_univ_eq_sum_range (fun k => G.s ^ k * (G.X k ω d).val) G.n).symm

end ExtendedRiemannHypothesis_1.NumberFieldResidues_2.ResidueFieldReduction_1
