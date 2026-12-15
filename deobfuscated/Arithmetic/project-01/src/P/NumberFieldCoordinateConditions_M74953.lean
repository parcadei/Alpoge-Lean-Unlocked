import Mathlib
import P.DistLeOfRareResidueError_M16618
set_option autoImplicit false

noncomputable section
namespace MatrixSubmoduleGeometry
open Matrix Complex

section Basic
variable {ι : Type}

private lemma eval_add_eq_mul (s t : ℝ) : eval_product_coeff_relation (s + t) = eval_product_coeff_relation s * eval_product_coeff_relation t := by
  unfold eval_product_coeff_relation; rw [← Complex.exp_add]; push_cast; ring_nf

private lemma norm_q_param_1 (t : ℝ) : ‖eval_product_coeff_relation t‖ = 1 := by
  unfold eval_product_coeff_relation
  rw [Complex.norm_exp]
  simp

private lemma product_coefficient_relation_eq_one (z : ℤ) : eval_product_coeff_relation z = 1 := by
  unfold eval_product_coeff_relation
  have : (2 * (Real.pi : ℂ) * I * ((z : ℝ) : ℂ)) = (z : ℂ) * (2 * Real.pi * I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

private lemma character_int_mul (z : ℤ) (t : ℝ) : eval_product_coeff_relation (z * t) = eval_product_coeff_relation t ^ z := by
  unfold eval_product_coeff_relation
  rw [← Complex.exp_int_mul]; push_cast; ring_nf

private lemma adjoint_separator_add_left_2 [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) : exists_integral_adjoint_separator E (x + y) z = exists_integral_adjoint_separator E x z + exists_integral_adjoint_separator E y z := by
  simp [exists_integral_adjoint_separator, add_dotProduct]

private lemma separator_triangle_inequality [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) : exists_integral_adjoint_separator E x (y + z) = exists_integral_adjoint_separator E x y + exists_integral_adjoint_separator E x z := by
  simp [exists_integral_adjoint_separator, mulVec_add, dotProduct_add]

private lemma pairing_fraction_eq [Fintype ι] (E : Matrix ι ι ℤ) (M N : ℕ) (x y : ι → ℤ) :
    exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq M x) (exists_fraction_of_adjoin_eq N y) = ((x ⬝ᵥ E *ᵥ y : ℤ) : ℝ) / (M * N) := by
  simp only [exists_integral_adjoint_separator, exists_fraction_of_adjoin_eq, dotProduct, mulVec, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma reduce_vector_add (N : ℕ) (x y : ι → ℤ) : exists_fraction_of_adjoin_eq N (x + y) = exists_fraction_of_adjoin_eq N x + exists_fraction_of_adjoin_eq N y := by
  ext i; simp [exists_fraction_of_adjoin_eq, add_div]

private lemma fraction_double_cancel {N n : ℕ} (hn : N = 2 * n) (hN : 0 < N) (x : ι → ℤ) :
    exists_fraction_of_adjoin_eq N ((n : ℤ) • x) = exists_fraction_of_adjoin_eq 2 x := by
  have form_nonneg_of_mem : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  ext i; simp only [exists_fraction_of_adjoin_eq, Pi.smul_apply, smul_eq_mul, hn]; push_cast
  field_simp

private lemma theta_norm_periodic [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
    (hθ : EvenAutomorphicFunctionConditions E J θ) (p : ι → ℝ) (d : ι → ℤ) : ‖θ (p + mixed_monomial_coordinate d)‖ = ‖θ p‖ := by
  have h2 : ‖eval_product_coeff_relation (exists_integral_adjoint_separator E (mixed_monomial_coordinate d) p / 2) * θ (p + mixed_monomial_coordinate d)‖ = ‖θ p‖ := by
    have e : eval_product_coeff_relation (exists_integral_adjoint_separator E (mixed_monomial_coordinate d) p / 2) * θ (p + mixed_monomial_coordinate d) = PeriodUniformization E (mixed_monomial_coordinate d) θ p := rfl
    rcases hθ.eve_101 d with h' | h' <;> simp [e, h']
  rwa [norm_mul, norm_q_param_1, one_mul] at h2

private lemma norm_theta_half_eq_of_mod_two [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
    (hθ : EvenAutomorphicFunctionConditions E J θ) (a a' : ι → ℤ) (h : ∀ i, (a i : ZMod 2) = a' i) :
    ‖θ (exists_fraction_of_adjoin_eq 2 a)‖ = ‖θ (exists_fraction_of_adjoin_eq 2 a')‖ := by
  have hd : ∀ i, ∃ d : ℤ, a i = a' i + 2 * d := by
    intro i
    obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (a' i) (a i) 2).1 (h i).symm
    exact ⟨d, by push_cast at hd; linarith⟩
  choose d hd using hd
  have : exists_fraction_of_adjoin_eq 2 a = exists_fraction_of_adjoin_eq 2 a' + mixed_monomial_coordinate d := by
    ext i; simp only [exists_fraction_of_adjoin_eq, mixed_monomial_coordinate, Pi.add_apply, hd i]; push_cast; ring
  rw [this, theta_norm_periodic hθ]

private lemma rational_phase_mem_field (K : IntermediateField ℚ ℂ) {N : ℕ} (hK : eval_product_coeff_relation (1 / (2 * N ^ 2)) ∈ K) (hN : 0 < N)
    (z : ℤ) (q : ℕ) (hq : q ∣ 2 * N ^ 2) : eval_product_coeff_relation (z / q) ∈ K := by
  obtain ⟨r, hr⟩ := hq
  have tan_101 : (q : ℝ) ≠ 0 := by
    rintro h0; simp at h0; subst h0; simp at hr; omega
  have : (z : ℝ) / q = ((z * r : ℤ) : ℝ) * (1 / (2 * N ^ 2)) := by
    have hr' : (2 * (N : ℝ) ^ 2) = q * r := by exact_mod_cast hr
    rw [hr']; push_cast
    have hr0 : (r : ℝ) ≠ 0 := by
      rintro h0; rw [h0, mul_zero] at hr'; have : (0 : ℝ) < 2 * N ^ 2 := by positivity
      linarith
    field_simp
  rw [this, character_int_mul]
  exact zpow_mem hK _

private lemma norm_conjugate_root_eq_one (K : IntermediateField ℚ ℂ) (τ : K ≃ₐ[ℚ] K) (x : K) (q : ℕ) (hq : 0 < q)
    (z : ℤ) (hx : (x : ℂ) = eval_product_coeff_relation (z / q)) : ‖(τ x : ℂ)‖ = 1 := by
  have h1 : x ^ q = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow, hx, IntermediateField.coe_one, ← zpow_natCast, ← character_int_mul]
    have tan_101 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have : ((q : ℤ) : ℝ) * ((z : ℝ) / q) = ((z : ℤ) : ℝ) := by push_cast; field_simp
    rw [this, product_coefficient_relation_eq_one]
  have h2 : (τ x) ^ q = 1 := by rw [← map_pow, h1, map_one]
  apply Complex.norm_eq_one_of_pow_eq_one (n := q) _ hq.ne'
  rw [← IntermediateField.coe_pow, h2, IntermediateField.coe_one]

private lemma is_unit_cast_of_coprime {d M : ℤ} {q : ℕ} (h : IsCoprime d M) (hq : (q : ℤ) ∣ M) :
    IsUnit (d : ZMod q) := by
  obtain ⟨x, y, hxy⟩ := h
  have h' := congrArg (Int.cast : ℤ → ZMod q) hxy
  push_cast at h'
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd M q).2 hq, mul_zero, add_zero] at h'
  exact ⟨⟨_, _, by rw [mul_comm]; exact h', h'⟩, rfl⟩

private lemma cast_mul_vec_zmod [Fintype ι] (q : ℕ) (u : Matrix ι ι ℤ) (x : ι → ℤ) :
    (fun i => (((u *ᵥ x) i : ℤ) : ZMod q)) = u.map (Int.cast : ℤ → ZMod q) *ᵥ fun i => (x i : ZMod q) := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom (ZMod q)) u x i

private lemma cast_val_vector (q : ℕ) [NeZero q] (x : ι → ZMod q) :
    (fun i => (((x i).val : ℤ) : ZMod q)) = x := by
  funext i; simp

private lemma mul_vec_injective_of_left_inverse_smul [Fintype ι] [DecidableEq ι] {q : ℕ} (U : Matrix ι ι (ZMod q))
    (hU : IsUnit U.det) : Function.Injective (U *ᵥ ·) := by
  intro x y hxy
  have := congrArg (U⁻¹ *ᵥ ·) hxy
  simpa [mulVec_mulVec, nonsing_inv_mul U hU] using this

private lemma theta_action_restrict_half_periods [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {N n : ℕ}
    (hn : N = 2 * n) (hN : 0 < N) {σ' : ℂ ≃+* ℂ} {u : Matrix ι ι ℤ} {κ : ℂ} {e : ι → ℤ}
    (hc : ∀ a, σ' (θ (exists_fraction_of_adjoin_eq N a)) = κ * PeriodUniformization E (exists_fraction_of_adjoin_eq 2 e) θ (exists_fraction_of_adjoin_eq N (u *ᵥ a))) (a : ι → ℤ) :
    σ' (θ (exists_fraction_of_adjoin_eq 2 a)) = κ * eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq 2 e) (exists_fraction_of_adjoin_eq 2 (u *ᵥ a)) / 2) * θ (exists_fraction_of_adjoin_eq 2 (u *ᵥ a + e)) := by
  have h := hc ((n : ℤ) • a)
  rw [fraction_double_cancel hn hN, mulVec_smul, fraction_double_cancel hn hN] at h
  rw [h, PeriodUniformization, reduce_vector_add]; ring

private lemma theta_multiplier_norm_of_coprime_det [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : EvenAutomorphicFunctionConditions E J θ) (eva_108 : ∃ a, θ (exists_fraction_of_adjoin_eq 2 a) ≠ 0) {u : Matrix ι ι ℤ} {M : ℤ}
    (hcop : IsCoprime u.det M) (hM : (2 : ℤ) ∣ M) {κ : ℂ} {e : ι → ℤ}
    (hr : ∀ a, ‖θ (exists_fraction_of_adjoin_eq 2 a)‖ = ‖κ‖ * ‖θ (exists_fraction_of_adjoin_eq 2 (u *ᵥ a + e))‖) : ‖κ‖ = 1 := by
  set U := u.map (Int.cast : ℤ → ZMod 2)
  have hU : IsUnit U.det := by
    have := RingHom.map_det (Int.castRingHom (ZMod 2)) u
    simp only [eq_intCast] at this
    rw [show U.det = ((Int.castRingHom (ZMod 2)).mapMatrix u).det from rfl, ← this]
    exact is_unit_cast_of_coprime hcop (by exact_mod_cast hM)
  set g : (ι → ZMod 2) → ℝ := fun x => ‖θ (exists_fraction_of_adjoin_eq 2 fun i => ((x i).val : ℤ))‖
  have hg : ∀ a : ι → ℤ, g (fun i => (a i : ZMod 2)) = ‖θ (exists_fraction_of_adjoin_eq 2 a)‖ := fun a =>
    norm_theta_half_eq_of_mod_two hθ _ _ fun i => by simp
  set f : (ι → ZMod 2) → (ι → ZMod 2) := fun x => U *ᵥ x + fun i => (e i : ZMod 2)
  have hf : Function.Bijective f := by
    refine Finite.injective_iff_bijective.1 fun x y hxy => mul_vec_injective_of_left_inverse_smul U hU ?_
    simpa [f] using hxy
  have exists_square_parameter_configuration : ∀ x, g x = ‖κ‖ * g (f x) := by
    intro x
    have := hr fun i => ((x i).val : ℤ)
    rw [← hg (u *ᵥ _ + e)] at this
    convert this using 3
    funext i
    simp only [f, Pi.add_apply, Int.cast_add]
    rw [congrFun (cast_mul_vec_zmod 2 u _) i, cast_val_vector]
  have hsum : ∑ x, g x = ‖κ‖ * ∑ x, g x := by
    conv_lhs => rw [Finset.sum_congr rfl fun x _ => exists_square_parameter_configuration x]
    rw [← Finset.mul_sum, hf.sum_comp g]
  have hpos : 0 < ∑ x, g x := by
    obtain ⟨a, ha⟩ := eva_108
    refine Finset.sum_pos' (fun x _ => norm_nonneg _) ⟨fun i => (a i : ZMod 2), Finset.mem_univ _, ?_⟩
    rw [hg a]; exact norm_pos_iff.2 ha
  have : (‖κ‖ - 1) * ∑ x, g x = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

private lemma character_bilinear_identity [Fintype ι] (E : Matrix ι ι ℤ) (M N : ℕ) (x y : ι → ℤ) :
    eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq M x) (exists_fraction_of_adjoin_eq N y) / 2) = eval_product_coeff_relation (((x ⬝ᵥ E *ᵥ y : ℤ) : ℝ) / ((2 * M * N : ℕ) : ℝ)) := by
  rw [pairing_fraction_eq]; push_cast; ring_nf

private lemma inv_mem_submonoid_of_finite {G : Type*} [Group G] [Finite G] (S : Submonoid G) {x : G}
    (hx : x ∈ S) : x⁻¹ ∈ S := by
  have h1 := orderOf_pos x
  have : x⁻¹ = x ^ (orderOf x - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel h1, pow_orderOf_eq_one]
  rw [this]; exact S.pow_mem hx _

end Basic

section Group
variable {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ)
  (k K : IntermediateField ℚ ℂ) (N m : ℕ) (L : AddSubgroup (ι → ℤ)) (hΦ : ∀ a b, projective_residue_value E θ N a b ∈ K)

private def preserves_edge_data (σ : K ≃ₐ[ℚ] K) : Prop := ∀ x : K, (x : ℂ) ∈ k → σ x = x

private def Num_100 (γ : (K ≃ₐ[ℚ] K) × ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))) : Prop :=
  preserves_edge_data k K γ.1 ∧ (∀ a ∈ L, ∃ a' ∈ L, γ.2 (dist_le_of_rare_residue_error N (m • a)) = dist_le_of_rare_residue_error N (m • a')) ∧
  ∀ a, ∃ (a' : ι → ZMod (2 * N ^ 2)) (c : K), (∀ τ, preserves_edge_data k K τ → ‖(τ c : ℂ)‖ = 1) ∧
    ∀ b, γ.1 ⟨_, hΦ a b⟩ = c * ⟨_, hΦ a' (γ.2 b)⟩

private def compatible_automorphism_submonoid :
    Submonoid ((K ≃ₐ[ℚ] K) × ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))) where
  carrier := {γ | Num_100 E θ k K N m L hΦ γ}
  one_mem' := by
    refine ⟨fun x _ => rfl, fun a ha => ⟨a, ha, rfl⟩, fun a => ⟨a, 1, fun τ _ => by simp, fun b => ?_⟩⟩
    simp
  mul_mem' := by
    rintro ⟨σ₁, v₁⟩ ⟨σ₂, v₂⟩ ⟨hf₁, hL₁, hT₁⟩ ⟨hf₂, hL₂, hT₂⟩
    refine ⟨fun x hx => ?_, fun a ha => ?_, fun a => ?_⟩
    · simp only [Prod.fst_mul, AlgEquiv.mul_apply]
      rw [hf₂ x hx, hf₁ x hx]
    · obtain ⟨a₂, ha₂, e₂⟩ := hL₂ a ha
      obtain ⟨a₁, ha₁, e₁⟩ := hL₁ a₂ ha₂
      exact ⟨a₁, ha₁, by simp only [Prod.snd_mul, LinearEquiv.mul_apply]; rw [e₂, e₁]⟩
    · obtain ⟨a₂, c₂, hc₂, e₂⟩ := hT₂ a
      obtain ⟨a₁, c₁, hc₁, e₁⟩ := hT₁ a₂
      refine ⟨a₁, σ₁ c₂ * c₁, fun τ hτ => ?_, fun b => ?_⟩
      · have h_loc_21455 : preserves_edge_data k K (τ * σ₁) := fun x hx => by
          rw [AlgEquiv.mul_apply, hf₁ x hx, hτ x hx]
        rw [map_mul, IntermediateField.coe_mul, norm_mul, ← AlgEquiv.mul_apply, hc₂ _ h_loc_21455, hc₁ _ hτ,
          one_mul]
      · simp only [Prod.fst_mul, Prod.snd_mul, AlgEquiv.mul_apply, LinearEquiv.mul_apply]
        rw [e₂, map_mul, e₁, mul_assoc]

omit [DecidableEq ι] in
private lemma residue_mul_vec (u : Matrix ι ι ℤ) (x : ι → ℤ) :
    dist_le_of_rare_residue_error N (u *ᵥ x) = u.map (Int.cast : ℤ → ZMod (2 * N ^ 2)) *ᵥ dist_le_of_rare_residue_error N x :=
  cast_mul_vec_zmod _ u x

private lemma weighted_finset_estimate (h0 : uniformized_torsion_subgroup) (h_loc_13632 : automorphic_period_and_dual_lattice_laws) {J : Matrix ι ι ℝ} {η : ℝ} (hθ : EvenAutomorphicFunctionConditions E J θ)
    (hD : BoundedArithmeticTheta k θ η) (hN : 0 < N) (exi_115 : Even N) (h_le_8571 : k ≤ K) (hK : eval_product_coeff_relation (1 / (2 * N ^ 2)) ∈ K)
    (hlift : ∀ σ : K ≃ₐ[ℚ] K, ∃ σ' : ℂ ≃+* ℂ, ∀ x : K, σ' x = σ x)
    (h_loc_19729 : compatible_group_actions E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L)) (σ : K ≃ₐ[ℚ] K) (hσ : preserves_edge_data k K σ) :
    ∃ v, Num_100 E θ k K N m L hΦ (σ, v) := by
  obtain ⟨n, hn⟩ : ∃ n, N = 2 * n := by obtain ⟨n, hn⟩ := exi_115; exact ⟨n, by omega⟩
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨σ', hσ'⟩ := hlift σ
  have h_mem_2121 : ∀ x ∈ k, σ' x = x := fun x hx => by
    rw [hσ' ⟨x, h_le_8571 hx⟩, hσ ⟨x, h_le_8571 hx⟩ hx]
  obtain ⟨u, hcomp, h_loc_15828⟩ := h_loc_19729 σ' h_mem_2121 N hN
  have hcop := (h0 ι E θ σ' u N hN).2 hθ.cont_diff_and_polynomial_of_linear_generators.exists_universal_support_polynomial hcomp
  obtain ⟨⟨κ, e, hc1⟩, nor_101⟩ := hcomp
  set U : Matrix ι ι (ZMod (2 * N ^ 2)) := u.map Int.cast
  have hU : IsUnit U.det := by
    have := RingHom.map_det (Int.castRingHom (ZMod (2 * N ^ 2))) u
    simp only [eq_intCast] at this
    rw [show U.det = ((Int.castRingHom _).mapMatrix u).det from rfl, ← this]
    exact is_unit_cast_of_coprime hcop (by push_cast; exact dvd_refl _)
  let v : (ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)) := AddEquiv.toIntLinearEquiv
    { toFun := (U *ᵥ ·), invFun := (U⁻¹ *ᵥ ·),
      left_inv := fun x => by simp [mulVec_mulVec, nonsing_inv_mul U hU],
      right_inv := fun x => by simp [mulVec_mulVec, mul_nonsing_inv U hU],
      map_add' := mulVec_add U }
  have wed_100 : ∀ b, v b = U *ᵥ b := fun _ => rfl
  have hh : ∀ a, θ (exists_fraction_of_adjoin_eq 2 a) = κ * eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq 2 e) (exists_fraction_of_adjoin_eq 2 (u *ᵥ a)) / 2) * θ (exists_fraction_of_adjoin_eq 2 (u *ᵥ a + e)) :=
    fun a => by rw [← theta_action_restrict_half_periods hn hN hc1, h_mem_2121 _ (hD.mem a)]
  have hκ : ‖κ‖ = 1 := by
    refine theta_multiplier_norm_of_coprime_det hθ hD.ne hcop (M := 2 * (N : ℤ) ^ 2) (e := e) ⟨_, rfl⟩ fun a => ?_
    conv_lhs => rw [hh a]
    rw [norm_mul, norm_mul, norm_q_param_1, mul_one]
  have h_loc_9582 : 2 * 2 * 2 ∣ 2 * N ^ 2 := ⟨n ^ 2, by rw [hn]; ring⟩
  have h4 : 2 * 2 * N ∣ 2 * N ^ 2 := ⟨n, by rw [hn]; ring⟩
  obtain ⟨a₀, ha₀⟩ := hD.ne
  obtain ⟨h_loc_4676, h_arg_609⟩ : ∃ z, eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq 2 e) (exists_fraction_of_adjoin_eq 2 (u *ᵥ a₀)) / 2) = z := ⟨_, rfl⟩
  have hh₀ := hh a₀
  rw [h_arg_609] at hh₀
  have h_loc_24990 : h_loc_4676 = eval_product_coeff_relation (((e ⬝ᵥ E *ᵥ (u *ᵥ a₀) : ℤ) : ℝ) / ((2 * 2 * 2 : ℕ) : ℝ)) := by
    rw [← h_arg_609, character_bilinear_identity]
  have h_loc_21639 : h_loc_4676 ∈ K := by rw [h_loc_24990]; exact rational_phase_mem_field K hK hN _ _ h_loc_9582
  have eva_108 : h_loc_4676 * θ (exists_fraction_of_adjoin_eq 2 (u *ᵥ a₀ + e)) ≠ 0 := by
    intro h_loc_23187; apply ha₀; rw [hh₀, mul_assoc, h_loc_23187, mul_zero]
  have h_mem_1116 : κ ∈ K := by
    have : κ = θ (exists_fraction_of_adjoin_eq 2 a₀) * (h_loc_4676 * θ (exists_fraction_of_adjoin_eq 2 (u *ᵥ a₀ + e)))⁻¹ := by
      rw [hh₀, mul_assoc κ, mul_inv_cancel_right₀ eva_108]
    rw [this]
    exact mul_mem (h_le_8571 (hD.mem a₀)) (inv_mem (mul_mem h_loc_21639 (h_le_8571 (hD.mem _))))
  have h_loc_13367 : ∀ τ : K ≃ₐ[ℚ] K, preserves_edge_data k K τ → ‖(τ ⟨κ, h_mem_1116⟩ : ℂ)‖ = 1 := by
    intro τ hτ
    have hrel : (⟨θ (exists_fraction_of_adjoin_eq 2 a₀), h_le_8571 (hD.mem a₀)⟩ : K) =
        ⟨κ, h_mem_1116⟩ * (⟨h_loc_4676, h_loc_21639⟩ * ⟨θ (exists_fraction_of_adjoin_eq 2 (u *ᵥ a₀ + e)), h_le_8571 (hD.mem _)⟩) :=
      Subtype.ext (by simp only [IntermediateField.coe_mul]; rw [hh₀, mul_assoc])
    have := congrArg (fun x => ‖((τ x : K) : ℂ)‖) hrel
    simp only [map_mul, IntermediateField.coe_mul, norm_mul] at this
    rw [hτ ⟨θ (exists_fraction_of_adjoin_eq 2 a₀), _⟩ (hD.mem a₀), hτ ⟨θ (exists_fraction_of_adjoin_eq 2 (u *ᵥ a₀ + e)), _⟩ (hD.mem _),
      norm_conjugate_root_eq_one K τ ⟨h_loc_4676, h_loc_21639⟩ 8 (by norm_num) _ h_loc_24990] at this
    have h1 : ‖θ (exists_fraction_of_adjoin_eq 2 a₀)‖ = ‖θ (exists_fraction_of_adjoin_eq 2 (u *ᵥ a₀ + e))‖ := by
      conv_lhs => rw [hh a₀]
      rw [norm_mul, norm_mul, norm_q_param_1, hκ]; ring
    have h2 : ‖θ (exists_fraction_of_adjoin_eq 2 (u *ᵥ a₀ + e))‖ ≠ 0 := by rw [← h1]; exact norm_ne_zero_iff.2 ha₀
    have h3 : (‖((τ ⟨κ, h_mem_1116⟩ : K) : ℂ)‖ - 1) * ‖θ (exists_fraction_of_adjoin_eq 2 (u *ᵥ a₀ + e))‖ = 0 := by
      linarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact absurd h h2
  refine ⟨v, hσ, fun a ha => ⟨u *ᵥ a, h_loc_15828 a ha, ?_⟩, fun a => ?_⟩
  · rw [wed_100, ← residue_mul_vec, mulVec_smul]
  obtain ⟨x, hx⟩ : ∃ x : ι → ℤ, x = fun i => ((a i).val : ℤ) := ⟨_, rfl⟩
  have h_lt_688 : eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq 2 e) (exists_fraction_of_adjoin_eq N (u *ᵥ x)) / 2) =
      eval_product_coeff_relation (((e ⬝ᵥ E *ᵥ (u *ᵥ x) : ℤ) : ℝ) / ((2 * 2 * N : ℕ) : ℝ)) := character_bilinear_identity _ _ _ _ _
  have h_mem_102 : eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq 2 e) (exists_fraction_of_adjoin_eq N (u *ᵥ x)) / 2) ∈ K := by
    rw [h_lt_688]; exact rational_phase_mem_field K hK hN _ _ h4
  refine ⟨dist_le_of_rare_residue_error N (u *ᵥ x + (n : ℤ) • e), ⟨κ, h_mem_1116⟩ * ⟨_, h_mem_102⟩, fun τ hτ => ?_, fun b => ?_⟩
  · rw [map_mul, IntermediateField.coe_mul, norm_mul, h_loc_13367 τ hτ,
      norm_conjugate_root_eq_one K τ _ (2 * 2 * N) (by positivity) _ h_lt_688, one_mul]
  obtain ⟨y, hy⟩ : ∃ y : ι → ℤ, y = fun i => ((b i).val : ℤ) := ⟨_, rfl⟩
  have hb : v b = dist_le_of_rare_residue_error N (u *ᵥ y) := by
    rw [wed_100, residue_mul_vec, hy]; congr 1; exact (cast_val_vector _ b).symm
  apply Subtype.ext
  simp only [IntermediateField.coe_mul]
  rw [← hσ', hb, (h_loc_13632 ι E J θ hθ).1 N hN]
  have L1 : σ' (θ (exists_fraction_of_adjoin_eq N y + exists_fraction_of_adjoin_eq N x)) = κ * PeriodUniformization E (exists_fraction_of_adjoin_eq 2 e) θ (exists_fraction_of_adjoin_eq N (u *ᵥ y) + exists_fraction_of_adjoin_eq N (u *ᵥ x)) := by
    rw [← reduce_vector_add, hc1, mulVec_add, reduce_vector_add]
  have maximal_valuation_difference : exists_fraction_of_adjoin_eq N (u *ᵥ x + (n : ℤ) • e) = exists_fraction_of_adjoin_eq N (u *ᵥ x) + exists_fraction_of_adjoin_eq 2 e := by rw [reduce_vector_add, fraction_double_cancel hn hN]
  have hP : projective_residue_value E θ N a b = eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N x) (exists_fraction_of_adjoin_eq N y) / 2) * θ (exists_fraction_of_adjoin_eq N y + exists_fraction_of_adjoin_eq N x) := by
    rw [hx, hy]; rfl
  change σ' (projective_residue_value E θ N a b) = _
  rw [hP, map_mul, nor_101, L1, maximal_valuation_difference]
  simp only [PeriodUniformization, adjoint_separator_add_left_2, separator_triangle_inequality, add_div, eval_add_eq_mul, add_assoc]
  ring

end Group

theorem differential_extension_of_torsion : uniformized_torsion_subgroup → automorphic_period_and_dual_lattice_laws → differential_extension_condition_2 := by
  intro h0 h_loc_13632 ι _ _ E J θ k K _ η N m L hΦ hθ hD hN exi_115 h_le_8571 hK hlift h_loc_19729
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  have : Finite ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2))) :=
    Finite.of_injective _ DFunLike.coe_injective
  refine ⟨{ compatible_automorphism_submonoid E θ k K N m L hΦ with inv_mem' := fun hx => inv_mem_submonoid_of_finite _ hx },
    fun σ hσ => weighted_finset_estimate E θ k K N m L hΦ h0 h_loc_13632 hθ hD hN exi_115 h_le_8571 hK hlift h_loc_19729 σ hσ,
    fun γ hγ => ?_⟩
  obtain ⟨-, hL, hT⟩ := hγ
  refine ⟨hL, fun a => ?_⟩
  obtain ⟨a', c, hc, he⟩ := hT a
  exact ⟨a', c, by simpa using hc 1 fun _ _ => rfl, fun b => by rw [he b]; rfl⟩

end MatrixSubmoduleGeometry
