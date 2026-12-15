module
public import P.ExistsResidueSpecialization_M30909
public import P.AuxiliaryPolynomialRelation_M27675
public import P.ExistsExtensionForPeriodInvariants_M75111
public import P.WeierstrassFunctionScaling_M54317
public import P.FinitePlaceOrderNatCastNonneg_M68412
public import P.UpperHalfPlaneValueNeZero_M43155
public import P.ModularPolynomialConditionHolds_M39187
public import P.FiniteSubmoduleProperty_M97068

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma integer_period_relation_trivial_1 {τ : ℍ} {m n : ℤ} (h : (m : ℂ) + n * τ = 0) :
    m = 0 ∧ n = 0 := by
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, coe_im,
    coe_re, zero_mul, add_zero, zero_add, Complex.zero_im, mul_eq_zero] at has_fderiv_at_im_of_has_deriv_at
  have hn : n = 0 := by
    rcases has_fderiv_at_im_of_has_deriv_at with h' | h'
    · exact_mod_cast h'
    · exact absurd h' τ.im_pos.ne'
  subst hn
  exact ⟨by simpa using h, rfl⟩

private lemma period_representatives_inv_scale {L Λ L' Λ' : PeriodPair} {s : Finset ℂ} {c : ℂ}
    (hc : c ≠ 0) (hL : ∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice)
    (hΛ : ∀ z, z ∈ Λ'.lattice ↔ c * z ∈ Λ.lattice) (hs : period_representatives L Λ s) :
    period_representatives L' Λ' (s.image (c⁻¹ * ·)) := by
  obtain ⟨hle, hmem, hinj, hcov⟩ := hs
  have hcc : ∀ t : ℂ, c * (c⁻¹ * t) = t := fun t ↦ mul_inv_cancel_left₀ hc t
  refine ⟨fun z hz ↦ (hΛ z).2 (hle ((hL z).1 hz)), ?_, ?_, ?_⟩
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ t ht rfl
    rw [hΛ, hL, hcc]
    exact hmem t ht
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ t ht rfl _ t' ht' rfl h
    rw [hL, mul_sub, hcc, hcc] at h
    rw [hinj t ht t' ht' h]
  · intro z hz
    rcases hcov (c * z) ((hΛ z).1 hz) with h | ⟨t, ht, h⟩
    · exact Or.inl ((hL z).2 h)
    · refine Or.inr ⟨c⁻¹ * t, Finset.mem_image_of_mem _ ht, ?_⟩
      rw [hL, mul_sub, hcc]
      exact h

private lemma prime_mul_scaled_period_mem_lattice {p : ℕ} [Fact p.Prime] (τ : ℍ) (a : Fin 2 → ZMod p) :
    (p : ℂ) * scaled_period_vector p a τ ∈ (period_pair_of_tau τ).lattice := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (p : ℂ) * scaled_period_vector p a τ = (a 0).val - (a 1).val * τ := by
    rw [scaled_period_vector]
    field_simp
  rw [e, PeriodPair.mem_lattice]
  refine ⟨(a 0).val, -((a 1).val : ℤ), ?_⟩
  simp only [period_pair_of_tau]
  push_cast
  ring

private lemma scaled_period_injective_mod_lattice {p : ℕ} [Fact p.Prime] {τ : ℍ} {a b : Fin 2 → ZMod p}
    (h : scaled_period_vector p a τ - scaled_period_vector p b τ ∈ (period_pair_of_tau τ).lattice) : a = b := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
  simp only [period_pair_of_tau, scaled_period_vector] at hmn
  rw [div_sub_div_same, eq_div_iff hp] at hmn
  have h0 : ((((a 0).val - (b 0).val - p * m : ℤ)) : ℂ) +
      ((((b 1).val - (a 1).val - p * n : ℤ)) : ℂ) * τ = 0 := by
    push_cast
    linear_combination -hmn
  obtain ⟨h₀, h₁⟩ := integer_period_relation_trivial_1 h0
  have com_102 : ∀ x y : ZMod p, ∀ k : ℤ, (x.val : ℤ) - y.val - p * k = 0 → x = y := by
    intro x y k hk
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    have hd : (x.val : ℤ) - y.val = 0 :=
      Int.eq_zero_of_abs_lt_dvd (m := (p : ℤ)) ⟨k, by linarith⟩ (by rw [abs_lt]; constructor <;> omega)
    exact ZMod.val_injective p (by omega)
  funext i
  fin_cases i
  · exact com_102 _ _ m h₀
  · exact (com_102 _ _ n h₁).symm

private lemma scaled_period_not_mem_lattice {p : ℕ} [Fact p.Prime] {τ : ℍ} {Λ : PeriodPair}
    {s : Finset ℂ} (hs : period_representatives (period_pair_of_tau τ) Λ s) (hp : Nat.Coprime p (s.card + 1))
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : scaled_period_vector p a τ ∉ Λ.lattice := by
  intro h
  have h₁ := finite_submodule_property _ _ s hs _ h
  have h₂ := prime_mul_scaled_period_mem_lattice τ a
  have hg := Nat.gcd_eq_gcd_ab p (s.card + 1)
  rw [Nat.Coprime.gcd_eq_one hp, Nat.cast_one] at hg
  have hx : scaled_period_vector p a τ ∈ (period_pair_of_tau τ).lattice := by
    have e : scaled_period_vector p a τ =
        ((p.gcdA (s.card + 1) : ℤ) : ℂ) * ((p : ℂ) * scaled_period_vector p a τ) +
          ((p.gcdB (s.card + 1) : ℤ) : ℂ) * (((s.card : ℂ) + 1) * scaled_period_vector p a τ) := by
      have hg' := congrArg (fun k : ℤ ↦ (k : ℂ)) hg
      push_cast at hg'
      linear_combination scaled_period_vector p a τ * hg'
    rw [e, ← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (Submodule.smul_mem _ _ h₂) (Submodule.smul_mem _ _ h₁)
  apply ha
  refine scaled_period_injective_mod_lattice (τ := τ) (b := 0) ?_
  simpa [scaled_period_vector] using hx

section Place_1

variable {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ} {w : HeightOneSpectrum (𝓞 L)}
  {K : Subfield ℂ} {hK : ∀ x : L, ι x ∈ K} {v : Valuation K ℝ≥0}

private lemma valuation_le_one_of_order_nonneg_3 (ring_hom_ext_of_surjective_mod : extends_prime_valuation ι w K hK v) {x : L}
    (hx : 0 ≤ finite_place_order w x) : v ⟨ι x, hK x⟩ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have e : (⟨ι 0, hK 0⟩ : K) = 0 := Subtype.ext (by simp)
    rw [e, map_zero]
    exact zero_le_one
  · rw [ring_hom_ext_of_surjective_mod x hx0]
    exact zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.2 hx)

private lemma valuation_lt_one_of_extends (ring_hom_ext_of_surjective_mod : extends_prime_valuation ι w K hK v) {x : L}
    (hx : w.valuation L x < 1) : v ⟨ι x, hK x⟩ < 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have e : (⟨ι 0, hK 0⟩ : K) = 0 := Subtype.ext (by simp)
    rw [e, map_zero]
    exact zero_lt_one
  · rw [ring_hom_ext_of_surjective_mod x hx0]
    refine zpow_lt_one_of_neg₀ one_lt_two (neg_lt_zero.2 ?_)
    unfold finite_place_order
    rw [neg_pos, ← WithZero.log_one]
    exact (WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hx0) one_ne_zero).2 hx

private lemma valuation_prime_and_j_constant_eq_one (ring_hom_ext_of_surjective_mod : extends_prime_valuation ι w K hK v) {n : ℕ} (form_nonneg_of_mem : n ≠ 0)
    (hn : finite_place_order w (n : L) = 0) : v (n : K) = 1 := by
  have e : (n : K) = ⟨ι n, hK n⟩ := Subtype.ext (by simp)
  rw [e, ring_hom_ext_of_surjective_mod _ (Nat.cast_ne_zero.2 form_nonneg_of_mem), hn, neg_zero, zpow_zero]

end Place_1

theorem period_comparison_of_integral_invariant {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) {p : ℕ} [Fact p.Prime] (τ : ℍ) (j : L)
    (hj : ι j = modular_discriminant τ) (h_loc_11716 : 0 ≤ finite_place_order w j) {Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : period_representatives (period_pair_of_tau τ) Λ₁ s₁) (hs₂ : period_representatives (period_pair_of_tau τ) Λ₂ s₂)
    (hw : finite_place_order w ((6 * p * (s₁.card + 1) * (s₂.card + 1) : ℕ) : L) = 0)
    (hsize : 24 * (s₁.card + s₂.card + 2) < p ^ 2)
    (h_loc_6042 : Nat.Coprime p ((s₁.card + 1) * (s₂.card + 1)))
    (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (h_loc_16821 : ∀ k v, ι (ξ 0 k v) = period_function k Λ₁ (scaled_period_vector p v τ))
    (h_loc_21874 : ∀ k v, ι (ξ 1 k v) = period_function k Λ₂ (scaled_period_vector p v τ))
    (hcong : ∀ k v, v ≠ 0 → w.valuation L (ξ 0 k v - ξ 1 k v) < 1) :
    Λ₁.lattice = Λ₂.lattice := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hD : upper_half_plane_value τ = period_invariant (period_pair_of_tau τ) := by
    simp only [upper_half_plane_value, upper_half_plane_function, upper_half_plane_function_1, period_invariant]
    ring
  have hD0 : period_invariant (period_pair_of_tau τ) ≠ 0 := hD ▸ upper_half_plane_value_ne_zero_1 τ
  obtain ⟨c, h_le_3098⟩ :=
    IsAlgClosed.exists_pow_nat_eq (period_invariant (period_pair_of_tau τ))⁻¹ (by norm_num : 0 < 12)
  have hc : c ≠ 0 := by
    rintro rfl
    exact inv_ne_zero hD0 (by simpa using h_le_3098.symm)
  obtain ⟨M, hM, h_le_7088, h_loc_867, -⟩ := exists_scaled_period_pair (period_pair_of_tau τ) hc
  obtain ⟨h_arg_13596, h_cont_51, -, -, -⟩ := exists_scaled_period_pair Λ₁ hc
  obtain ⟨h_arg_5277, h_le_6791, -, -, -⟩ := exists_scaled_period_pair Λ₂ hc
  have h_loc_18214 := period_representatives_inv_scale hc hM h_cont_51 hs₁
  have h_loc_15770 := period_representatives_inv_scale hc hM h_le_6791 hs₂
  have hcard : ∀ s : Finset ℂ, (s.image (c⁻¹ * ·)).card = s.card := fun s ↦
    Finset.card_image_of_injective _ (mul_right_injective₀ (inv_ne_zero hc))
  have hΔ : period_invariant M = 1 := by
    have e : period_invariant M = c ^ 12 * period_invariant (period_pair_of_tau τ) := by
      simp only [period_invariant, h_le_7088, h_loc_867]
      ring
    rw [e, h_le_3098, inv_mul_cancel₀ hD0]
  have blo_104 : modular_value_1 τ = ι j := by rw [hj]; exact modular_polynomial_condition_holds τ
  have h_loc_2375 : M.g₂ ^ 3 * 1728 = ι j := by
    rw [← blo_104, modular_value_1, hD, upper_half_plane_function, h_le_7088]
    have e : (c ^ 4 * (period_pair_of_tau τ).g₂) ^ 3 = c ^ 12 * (period_pair_of_tau τ).g₂ ^ 3 := by ring
    rw [e, h_le_3098]
    field_simp
    ring
  have h_loc_8695 : 27 * M.g₃ ^ 2 * 1728 = ι j - 1728 := by
    have h := hΔ
    rw [period_invariant] at h
    linear_combination (-1728) * h + h_loc_2375
  have halg : ∀ x : L, IsAlgebraic ℚ (ι x) := fun x ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom ι.toRatAlgHom
  have h_loc_19818 : IsAlgebraic ℚ M.g₂ := by
    refine IsAlgebraic.of_pow (n := 3) (by norm_num) ?_
    have e : M.g₂ ^ 3 = ι (j / 1728) := by
      rw [map_div₀, map_ofNat, ← h_loc_2375]
      field_simp
    rw [e]
    exact halg _
  have h_loc_18770 : IsAlgebraic ℚ M.g₃ := by
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    have e : M.g₃ ^ 2 = ι ((j - 1728) / (27 * 1728)) := by
      rw [map_div₀, map_sub, map_mul, map_ofNat, map_ofNat, ← h_loc_8695]
      field_simp
    rw [e]
    exact halg _
  obtain ⟨m, h_loc_5267⟩ : ∃ m, m = p * (s₁.card + 1) * (s₂.card + 1) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [h_loc_5267]
    exact Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hp0) (Nat.succ_pos _)) (Nat.succ_pos _)
  obtain ⟨K, hK, v, ring_hom_ext_of_surjective_mod, h_arg_4440, h_arg_3434, h_le_1872⟩ := exists_extension_for_period_invariants ι w M h_loc_19818 h_loc_18770 hm0
  have hw' : ∀ x y : ℕ, x * y = 6 * p * (s₁.card + 1) * (s₂.card + 1) → y ≠ 0 →
      finite_place_order w (x : L) = 0 := by
    intro x y hxy hy
    refine finite_place_order_left_eq_zero hy ?_
    rw [← Nat.cast_mul, hxy]
    exact hw
  have polynomial_span_condition_holds : v 2 = 1 := by
    have h := valuation_prime_and_j_constant_eq_one ring_hom_ext_of_surjective_mod (n := 2) (by norm_num)
      (hw' 2 (3 * m) (by rw [h_loc_5267]; ring) (by omega))
    simpa using h
  have h_le_6051 : v 3 = 1 := by
    have h := valuation_prime_and_j_constant_eq_one ring_hom_ext_of_surjective_mod (n := 3) (by norm_num)
      (hw' 3 (2 * m) (by rw [h_loc_5267]; ring) (by omega))
    simpa using h
  have hvm : v (m : K) = 1 :=
    valuation_prime_and_j_constant_eq_one ring_hom_ext_of_surjective_mod hm0.ne' (hw' m 6 (by rw [h_loc_5267]; ring) (by norm_num))
  have h_loc_4887 : v (1728 : K) = 1 := by
    rw [show (1728 : K) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, polynomial_span_condition_holds, h_le_6051]
    norm_num
  have h_loc_23516 : v (27 : K) = 1 := by
    rw [show (27 : K) = 3 ^ 3 by norm_num, map_pow, h_le_6051]
    norm_num
  have h_le_7274 : v ⟨ι j, hK j⟩ ≤ 1 := valuation_le_one_of_order_nonneg_3 ring_hom_ext_of_surjective_mod h_loc_11716
  have hv₂ : v ⟨M.g₂, h_arg_4440⟩ ≤ 1 := by
    have e : (⟨M.g₂, h_arg_4440⟩ : K) ^ 3 * 1728 = ⟨ι j, hK j⟩ :=
      Subtype.ext (by push_cast; exact h_loc_2375)
    have h := congrArg v e
    rw [map_mul, map_pow, h_loc_4887, mul_one] at h
    exact (pow_le_one_iff_of_nonneg zero_le (by norm_num)).1 (h ▸ h_le_7274)
  have valuation_third_le_one : v ⟨M.g₃, h_arg_3434⟩ ≤ 1 := by
    have e : 27 * (⟨M.g₃, h_arg_3434⟩ : K) ^ 2 * 1728 = ⟨ι j, hK j⟩ - 1728 :=
      Subtype.ext (by push_cast; exact h_loc_8695)
    have h := congrArg v e
    rw [map_mul, map_mul, map_pow, h_loc_4887, h_loc_23516, one_mul, mul_one] at h
    have hle : v (⟨ι j, hK j⟩ - 1728) ≤ 1 := (v.map_sub _ _).trans (max_le h_le_7274 h_loc_4887.le)
    exact (pow_le_one_iff_of_nonneg zero_le (by norm_num)).1 (h ▸ hle)
  obtain ⟨f, hf⟩ : ∃ f : (Fin 2 → ZMod p) → ℂ, f = fun a ↦ c⁻¹ * scaled_period_vector p a τ := ⟨_, rfl⟩
  have hcf : ∀ a, c * f a = scaled_period_vector p a τ := fun a ↦ by
    rw [hf]
    exact mul_inv_cancel_left₀ hc _
  have hfinj : ∀ a b, f a - f b ∈ M.lattice → a = b := by
    intro a b h
    rw [hM, mul_sub, hcf, hcf] at h
    exact scaled_period_injective_mod_lattice h
  obtain ⟨Z, int_109⟩ : ∃ Z : Finset ℂ, Z = (Finset.univ.filter (· ≠ (0 : Fin 2 → ZMod p))).image f :=
    ⟨_, rfl⟩
  have h_mem_616 : ∀ z ∈ Z, ∃ a, a ≠ 0 ∧ f a = z := by
    intro z hz
    rw [int_109] at hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨a, (Finset.mem_filter.1 ha).2, rfl⟩
  have h_loc_16683 : Z.card = p ^ 2 - 1 := by
    rw [int_109, Finset.card_image_of_injOn, Finset.filter_ne', Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    intro a _ b _ hab
    exact hfinj a b (by rw [hab, sub_self]; exact M.lattice.zero_mem)
  have h_exists_100 : ∀ z ∈ Z, (m : ℂ) * z ∈ M.lattice := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := h_mem_616 z hz
    rw [hM, mul_left_comm, hcf]
    have e : (m : ℂ) * scaled_period_vector p a τ =
        (((s₁.card + 1) * (s₂.card + 1) : ℕ) : ℂ) * ((p : ℂ) * scaled_period_vector p a τ) := by
      rw [h_loc_5267]
      push_cast
      ring
    rw [e, ← nsmul_eq_mul]
    exact nsmul_mem (prime_mul_scaled_period_mem_lattice τ a) _
  have h_diff_52 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ M.lattice → z = z' := by
    intro z hz z' hz' h
    obtain ⟨a, -, rfl⟩ := h_mem_616 z hz
    obtain ⟨b, -, rfl⟩ := h_mem_616 z' hz'
    rw [hfinj a b h]
  have h_loc_16244 : ∀ z ∈ Z, z ∉ h_arg_13596.lattice := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := h_mem_616 z hz
    rw [h_cont_51, hcf]
    exact scaled_period_not_mem_lattice hs₁ (Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) h_loc_6042) ha
  have h_loc_9389 : ∀ z ∈ Z, z ∉ h_arg_5277.lattice := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := h_mem_616 z hz
    rw [h_le_6791, hcf]
    exact scaled_period_not_mem_lattice hs₂ (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) h_loc_6042) ha
  have hZc : 12 * ((s₁.image (c⁻¹ * ·)).card + (s₂.image (c⁻¹ * ·)).card + 1) < Z.card := by
    have h := hsize
    rw [h_loc_16683, hcard, hcard]
    generalize p ^ 2 = P at h ⊢
    omega
  have h_loc_6189 : ∀ (k : Fin 3), ∀ z ∈ Z, ∀ (h₁ : period_function k h_arg_13596 z ∈ K)
      (h₂ : period_function k h_arg_5277 z ∈ K), v (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1 := by
    intro k z hz h₁ h₂
    obtain ⟨a, ha, rfl⟩ := h_mem_616 z hz
    have e : (⟨_, h₁⟩ - ⟨_, h₂⟩ : K) = ⟨ι (ξ 0 k a - ξ 1 k a), hK _⟩ := by
      apply Subtype.ext
      show period_function k h_arg_13596 (f a) - period_function k h_arg_5277 (f a) = ι (ξ 0 k a - ξ 1 k a)
      rw [weierstrass_function_scaling k hc h_cont_51, weierstrass_function_scaling k hc h_le_6791, hcf, ← h_loc_16821, ← h_loc_21874, map_sub]
    rw [e]
    exact valuation_lt_one_of_extends ring_hom_ext_of_surjective_mod (hcong k a ha)
  obtain ⟨k, _, a, c', d, e, l, he, hl, h_loc_4741, local_valuation_transfer_of_variable_family, ha, hcd, h_loc_23654⟩ :=
    normalized_period_integrality M K v polynomial_span_condition_holds h_le_6051 h_arg_4440 h_arg_3434 hv₂ valuation_third_le_one hΔ hm0 hvm h_le_1872 h_loc_18214 h_loc_15770
      (by rw [hcard, h_loc_5267]; exact ⟨p * (s₂.card + 1), by ring⟩)
      (by rw [hcard, h_loc_5267]; exact ⟨p * (s₁.card + 1), by ring⟩) Z h_exists_100 h_loc_16244 h_loc_9389 h_diff_52 hZc h_loc_6189
  have heq := hermite_polynomial_identity_consequence h_loc_18214 h_loc_15770 he hl h_loc_4741 local_valuation_transfer_of_variable_family ha hcd h_loc_23654
  have h₁ : ∀ z, z ∈ Λ₁.lattice ↔ c⁻¹ * z ∈ h_arg_13596.lattice := fun z ↦ by
    rw [h_cont_51, mul_inv_cancel_left₀ hc]
  have h₂ : ∀ z, z ∈ Λ₂.lattice ↔ c⁻¹ * z ∈ h_arg_5277.lattice := fun z ↦ by
    rw [h_le_6791, mul_inv_cancel_left₀ hc]
  ext z
  rw [h₁, h₂, heq]

end Corollaries_1.SubspaceDegree
