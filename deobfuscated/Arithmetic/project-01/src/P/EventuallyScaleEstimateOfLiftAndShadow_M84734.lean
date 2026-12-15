import P.NumberFieldCoordinateConditions_M00896

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.ArithmeticMatrixTheory
open Matrix SiegelGeometry.weighted_degree_sequence_condition
variable {g : ℕ}

lemma germ_span_eq_of_mutual_mem (a b : IntegralLieBracketBasis g) : map_aeval_eq_zero_of_ker_le a b = ∑ j, (a (.inr j) * b (.inl j) - a (.inl j) * b (.inr j)) := by
  have : J (Fin g) ℤ *ᵥ b = Sum.elim (fun j => - b (.inr j)) (fun j => b (.inl j)) := by
    rw [J, fromBlocks_mulVec]; ext (j | j) <;> simp [neg_mulVec]
  rw [map_aeval_eq_zero_of_ker_le, this, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]; ring
lemma linearized_chart_skew (a b : IntegralLieBracketBasis g) : map_aeval_eq_zero_of_ker_le b a = -map_aeval_eq_zero_of_ker_le a b := by
  rw [germ_span_eq_of_mutual_mem, germ_span_eq_of_mutual_mem, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
@[simp] lemma linearized_chart_self (a : IntegralLieBracketBasis g) : map_aeval_eq_zero_of_ker_le a a = 0 := by have := linearized_chart_skew a a; omega
@[simp] lemma chart_pairing_add_left (a b c : IntegralLieBracketBasis g) : map_aeval_eq_zero_of_ker_le (a + b) c = map_aeval_eq_zero_of_ker_le a c + map_aeval_eq_zero_of_ker_le b c := by simp [map_aeval_eq_zero_of_ker_le, add_dotProduct]
@[simp] lemma linearized_chart_add_right (a b c : IntegralLieBracketBasis g) : map_aeval_eq_zero_of_ker_le a (b + c) = map_aeval_eq_zero_of_ker_le a b + map_aeval_eq_zero_of_ker_le a c := by
  simp [map_aeval_eq_zero_of_ker_le, mulVec_add, dotProduct_add]
@[simp] lemma linearized_chart_zsmul_left (k : ℤ) (a b : IntegralLieBracketBasis g) : map_aeval_eq_zero_of_ker_le (k • a) b = k * map_aeval_eq_zero_of_ker_le a b := by
  rw [map_aeval_eq_zero_of_ker_le, map_aeval_eq_zero_of_ker_le, smul_dotProduct, smul_eq_mul]
@[simp] lemma chart_pairing_zsmul_right (k : ℤ) (a b : IntegralLieBracketBasis g) : map_aeval_eq_zero_of_ker_le a (k • b) = k * map_aeval_eq_zero_of_ker_le a b := by
  rw [map_aeval_eq_zero_of_ker_le, map_aeval_eq_zero_of_ker_le, mulVec_smul, dotProduct_smul, smul_eq_mul]
@[simp] lemma linearized_chart_neg_left (a b : IntegralLieBracketBasis g) : map_aeval_eq_zero_of_ker_le (-a) b = -map_aeval_eq_zero_of_ker_le a b := by simp [map_aeval_eq_zero_of_ker_le]
@[simp] lemma linearized_chart_neg_right (a b : IntegralLieBracketBasis g) : map_aeval_eq_zero_of_ker_le a (-b) = -map_aeval_eq_zero_of_ker_le a b := by simp [map_aeval_eq_zero_of_ker_le, mulVec_neg]
@[simp] lemma linearized_chart_sub_left (a b c : IntegralLieBracketBasis g) : map_aeval_eq_zero_of_ker_le (a - b) c = map_aeval_eq_zero_of_ker_le a c - map_aeval_eq_zero_of_ker_le b c := by
  rw [sub_eq_add_neg, chart_pairing_add_left, linearized_chart_neg_left]; ring
@[simp] lemma linearized_chart_sub_right (a b c : IntegralLieBracketBasis g) : map_aeval_eq_zero_of_ker_le a (b - c) = map_aeval_eq_zero_of_ker_le a b - map_aeval_eq_zero_of_ker_le a c := by
  rw [sub_eq_add_neg, linearized_chart_add_right, linearized_chart_neg_right]; ring
@[simp] lemma linearized_chart_zero_left (a : IntegralLieBracketBasis g) : map_aeval_eq_zero_of_ker_le 0 a = 0 := by simp [map_aeval_eq_zero_of_ker_le]
@[simp] lemma linearized_chart_zero (a : IntegralLieBracketBasis g) : map_aeval_eq_zero_of_ker_le a 0 = 0 := by simp [map_aeval_eq_zero_of_ker_le]
lemma combine_theta_smul (k : ℤ) (n : IntegralLieBracketBasis g) : exists_combined_theta_data (k • n) = k ^ 2 * exists_combined_theta_data n := by
  rw [exists_combined_theta_data, exists_combined_theta_data, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

section ring
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : IntegralLieBracketBasis g → F}

lemma normalized_inverse_neg_1 (S : DerivationEmbeddingInvariance h ζ u) (a : ℤ) : ζ a * ζ (-a) = 1 := by rw [← S.normalized_inverse_data_add_1, add_neg_cancel, S.z0]
lemma theta_character_is_unit (S : DerivationEmbeddingInvariance h ζ u) (a : ℤ) : IsUnit (ζ a) := IsUnit.of_mul_eq_one _ (normalized_inverse_neg_1 S a)
lemma theta_nat_mul (S : DerivationEmbeddingInvariance h ζ u) (a : ℤ) (n : ℕ) : ζ (n * a) = ζ a ^ n := by
  induction n with
  | zero => simp [S.z0]
  | succ n ih => rw [pow_succ, ← ih, ← S.normalized_inverse_data_add_1]; congr 1; push_cast; ring
lemma int_cast_matrix_mul (S : DerivationEmbeddingInvariance h ζ u) {t : ℤ} (ht : ζ t = 1) (n : ℤ) : ζ (t * n) = 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [mul_comm, theta_nat_mul S, ht, one_pow]
  · have := normalized_inverse_neg_1 S (k * t)
    rw [theta_nat_mul S, ht, one_pow, one_mul] at this
    rw [← this]; congr 1; ring
lemma zeta_period_multiple_eq_one (S : DerivationEmbeddingInvariance h ζ u) (n : ℤ) : ζ (8 * h ^ 2 * n) = 1 := by
  refine int_cast_matrix_mul S ?_ n
  have : 8 * h ^ 2 = 4 * h ^ 2 + 4 * h ^ 2 := by ring
  rw [this, S.normalized_inverse_data_add_1, S.zeta_four_mul_sq_eq_neg_one]; ring
lemma theta_periodic (S : DerivationEmbeddingInvariance h ζ u) {a b : ℤ} (n : ℤ) (e : a = b + 8 * h ^ 2 * n) : ζ a = ζ b := by
  rw [e, S.normalized_inverse_data_add_1, zeta_period_multiple_eq_one S, mul_one]
lemma theta_pair_lattice_translation (S : DerivationEmbeddingInvariance h ζ u) (a n : IntegralLieBracketBasis g) : u (a + (4 * h) • n) = ζ (4 * h * map_aeval_eq_zero_of_ker_le n a) * u a := by
  have : (4 * h) • n = (2 * h) • ((2 : ℤ) • n) := by module
  rw [this, S.eve_101, combine_theta_smul, linearized_chart_zsmul_left]
  congr 1
  exact theta_periodic S (2 * exists_combined_theta_data n) (by ring)

lemma map_even_theta_relations {F' : Type} [CommRing F'] (S : DerivationEmbeddingInvariance h ζ u) (f : F →+* F') :
    DerivationEmbeddingInvariance h (fun n => f (ζ n)) (fun a => f (u a)) where
  z0 := by simp [S.z0]
  normalized_inverse_data_add_1 a b := by simp [S.normalized_inverse_data_add_1]
  zeta_four_mul_sq_eq_neg_one := by simp [S.zeta_four_mul_sq_eq_neg_one]
  even a := by simp [S.even]
  eve_101 a n := by simp only [S.eve_101, map_mul]
  riemann_theta_addition := S.riemann_theta_addition.imp fun s R a b c d y e => by
    have := congrArg f (R a b c d y e)
    simpa only [map_mul, map_pow, map_sum, map_ofNat] using this
lemma even_theta_relations_of_injective_map {F' : Type} [CommRing F'] (f : F →+* F') (hf : Function.Injective f)
    (S : DerivationEmbeddingInvariance h (fun n => f (ζ n)) (fun a => f (u a))) : DerivationEmbeddingInvariance h ζ u where
  z0 := hf (by simpa using S.z0)
  normalized_inverse_data_add_1 a b := hf (by simpa using S.normalized_inverse_data_add_1 a b)
  zeta_four_mul_sq_eq_neg_one := hf (by simpa using S.zeta_four_mul_sq_eq_neg_one)
  even a := hf (S.even a)
  eve_101 a n := hf (by simpa only [map_mul] using S.eve_101 a n)
  riemann_theta_addition := S.riemann_theta_addition.imp fun s R a b c d y e => hf (by
    simpa only [map_mul, map_pow, map_sum, map_ofNat] using R a b c d y e)
lemma rational_witness_smul (S : DerivationEmbeddingInvariance h ζ u) (κ : F) : DerivationEmbeddingInvariance h ζ (fun a => κ * u a) where
  z0 := S.z0
  normalized_inverse_data_add_1 := S.normalized_inverse_data_add_1
  zeta_four_mul_sq_eq_neg_one := S.zeta_four_mul_sq_eq_neg_one
  even a := by simp [S.even]
  eve_101 a n := by simp only [S.eve_101]; ring
  riemann_theta_addition := S.riemann_theta_addition.imp fun s R a b c d y e => by
    have := congrArg (fun t => κ ^ 4 * t) (R a b c d y e)
    simp only [Finset.mul_sum] at this
    refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun m _ => by ring))
lemma even_theta_relations_smul (k : ℤ) (S : DerivationEmbeddingInvariance (k * h) ζ u) :
    DerivationEmbeddingInvariance h (fun n => ζ (k ^ 2 * n)) (fun a => u (k • a)) where
  z0 := by simp [S.z0]
  normalized_inverse_data_add_1 a b := by rw [mul_add, S.normalized_inverse_data_add_1]
  zeta_four_mul_sq_eq_neg_one := by rw [← S.zeta_four_mul_sq_eq_neg_one]; congr 1; ring
  even a := by rw [smul_neg, S.even]
  eve_101 a n := by
    have : k • (a + (2 * h) • n) = k • a + (2 * (k * h)) • n := by module
    rw [this, S.eve_101, chart_pairing_zsmul_right]; congr 2; ring
  riemann_theta_addition := S.riemann_theta_addition.imp fun s R a b c d y e => by
    have e' : k • a + k • b + k • c + k • d + (2 : ℤ) • (k • y) = 0 := by
      have := congrArg (fun t => k • t) e
      simp only [smul_zero] at this
      rw [← this]; module
    rw [R _ _ _ _ _ e']
    refine Finset.sum_congr rfl fun m _ => ?_
    have q : ∀ x : IntegralLieBracketBasis g, k • x + k • y + (k * h) • weighted_product_bound m = k • (x + y + h • weighted_product_bound m) := fun x => by module
    rw [q, q, q, q, linearized_chart_zsmul_left]; congr 2; ring
lemma vanishes_on_lifts_smul (k : ℤ) (H : vanishes_on_lifts (k * h) u) : vanishes_on_lifts h (fun a => u (k • a)) := fun a => by
  obtain ⟨m, hm⟩ := H (k • a)
  refine ⟨m, ?_⟩
  have : k • (a + h • m) = k • a + (k * h) • m := by module
  simpa only [this] using hm
end ring

lemma finite_range_of_local_constancy {α : Type} (f : IntegralLieBracketBasis g → α) {N : ℤ} (hN : N ≠ 0) (hf : ∀ a n, f (a + N • n) = f a) :
    (Set.range f).Finite := by
  refine ((Set.finite_Icc (0 : IntegralLieBracketBasis g) fun _ => |N|).image f).subset ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨fun i => a i % N, ⟨fun i => Int.emod_nonneg _ hN, fun i => (Int.emod_lt_abs _ hN).le⟩, ?_⟩
  rw [← hf _ fun i => a i / N]
  congr 1; ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Int.emod_add_mul_ediv _ _
lemma valuation_le_of_norm_identity {α : Type} [LinearOrder α] (f : IntegralLieBracketBasis g → α) {N : ℤ} (hN : N ≠ 0)
    (hf : ∀ a n, f (a + N • n) = f a) : ∃ a, ∀ b, f b ≤ f a := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.exists_max_image _ id (finite_range_of_local_constancy f hN hf) (Set.range_nonempty f)
  exact ⟨a, fun b => ha _ ⟨b, rfl⟩⟩
lemma exists_min_of_periodic {α : Type} [LinearOrder α] (f : IntegralLieBracketBasis g → α) {N : ℤ} (hN : N ≠ 0)
    (hf : ∀ a n, f (a + N • n) = f a) : ∃ a, ∀ b, f a ≤ f b := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.exists_min_image _ id (finite_range_of_local_constancy f hN hf) (Set.range_nonempty f)
  exact ⟨a, fun b => ha _ ⟨b, rfl⟩⟩

lemma homogeneous_piece_bound_of_fg {Q ι : Type} [AddCommGroup Q] (p : ι → Q) (hf : (Set.range p).Finite)
    (h : ∀ a, ∃ b c, p a = (2 : ℤ) • (p b + p c)) : ∃ D : ℕ, Odd D ∧ ∀ a, D • p a = 0 := by
  obtain ⟨r, hr, h0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(2 : ℤ)}) (Submodule.span ℤ (Set.range p)) (Submodule.fg_span hf) (by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      obtain ⟨b, c, e⟩ := h a
      rw [e]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _)
        (add_mem (Submodule.subset_span ⟨b, rfl⟩) (Submodule.subset_span ⟨c, rfl⟩)))
  rw [Ideal.mem_span_singleton] at hr
  refine ⟨r.natAbs, ?_, fun a => ?_⟩
  · rw [Int.natAbs_odd]; obtain ⟨k, hk⟩ := hr; exact ⟨k, by omega⟩
  · have := h0 _ (Submodule.subset_span ⟨a, rfl⟩)
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq r with e | e
    · rw [← e]; exact this
    · rw [← neg_eq_zero, ← neg_smul, ← e]; exact this

section trop
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

structure EvenFourPointInequality (h : ℤ) (φ ψ : IntegralLieBracketBasis g → Γ) : Prop where
  even : ∀ a, φ (-a) = φ a
  riemann_theta_addition : ∀ a b c d y : IntegralLieBracketBasis g, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m : IntegralLieBracketBasis g, φ a * φ b * φ c * φ d ≤
    φ (a + y + h • m) * φ (b + y + h • m) * φ (c + y + h • m) * φ (d + y + h • m)
  le : ∀ a m, φ (a + h • m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + h • m) = ψ a
variable {h l : ℤ} {φ ψ : IntegralLieBracketBasis g → Γ}

lemma EvenFourPointInequality.diagonal_exponent_le_add_one (T : EvenFourPointInequality h φ ψ) (a b m : IntegralLieBracketBasis g) (e : b = a + h • m) : φ b ≤ ψ a := e ▸ T.le a m
lemma EvenFourPointInequality.term_le_of_neg_translate (T : EvenFourPointInequality h φ ψ) (a b m : IntegralLieBracketBasis g) (e : b = -(a + h • m)) : φ b ≤ ψ a := by
  rw [e, T.even]; exact T.le a m
lemma EvenFourPointInequality.eve_101 (T : EvenFourPointInequality h φ ψ) (a n : IntegralLieBracketBasis g) : ψ (a + h • n) = ψ a := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := T.ex (a + h • n)
    rw [← hm]; exact T.diagonal_exponent_le_add_one _ _ (n + m) (by module)
  · obtain ⟨m, hm⟩ := T.ex a
    rw [← hm]; exact T.diagonal_exponent_le_add_one _ _ (m - n) (by module)

lemma EvenFourPointInequality.exists_shift_four_point_bound (T : EvenFourPointInequality (2 * l) φ ψ) (X Y : IntegralLieBracketBasis g) :
    ∃ s : IntegralLieBracketBasis g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 ≤ (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 := by
  obtain ⟨m1, h1⟩ := T.ex (X + Y)
  obtain ⟨dot_product_singleton_words, h2⟩ := T.ex (X - Y)
  obtain ⟨ad_cube_apply_eq_ad_apply, h3⟩ := T.ex 0
  obtain ⟨s, hs⟩ : ∃ s, s = m1 + dot_product_singleton_words + (2 : ℤ) • ad_cube_apply_eq_ad_apply := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := T.riemann_theta_addition (X + Y + (2 * l) • m1) (X - Y + (2 * l) • dot_product_singleton_words) (0 + (2 * l) • ad_cube_apply_eq_ad_apply)
    (0 + (2 * l) • ad_cube_apply_eq_ad_apply) (-X - l • s) (by rw [hs]; module)
  rw [h1, h2, h3] at hm
  refine ⟨s, hm.trans ?_⟩
  have e1 := T.diagonal_exponent_le_add_one (Y + l • s) (X + Y + (2 * l) • m1 + (-X - l • s) + (2 * l) • m) (m1 + m - s) (by module)
  have e2 := T.term_le_of_neg_translate (Y + l • s) (X - Y + (2 * l) • dot_product_singleton_words + (-X - l • s) + (2 * l) • m) (-dot_product_singleton_words - m) (by module)
  have spe_100 := T.term_le_of_neg_translate (X + l • s) (0 + (2 * l) • ad_cube_apply_eq_ad_apply + (-X - l • s) + (2 * l) • m) (-ad_cube_apply_eq_ad_apply - m) (by module)
  calc _ ≤ ψ (Y + l • s) * ψ (Y + l • s) * ψ (X + l • s) * ψ (X + l • s) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e2) spe_100) spe_100
    _ = _ := by rw [sq]; ac_rfl
lemma EvenFourPointInequality.shifted_product_sq_le (T : EvenFourPointInequality (2 * l) φ ψ) (X Y s : IntegralLieBracketBasis g) :
    (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 ≤ ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 := by
  obtain ⟨n1, h1⟩ := T.ex (X + l • s)
  obtain ⟨power_growth_estimate_of_le_pow, h2⟩ := T.ex (Y + l • s)
  obtain ⟨p, hp⟩ : ∃ p, p = X + l • s + (2 * l) • n1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Y + l • s + (2 * l) • power_growth_estimate_of_le_pow := ⟨_, rfl⟩
  rw [← hp] at h1; rw [← hq] at h2
  obtain ⟨m, hm⟩ := T.riemann_theta_addition p p q (-q) (-p) (by module)
  rw [T.even, h1, h2] at hm
  have e1 := T.diagonal_exponent_le_add_one 0 (p + -p + (2 * l) • m) m (by module)
  have e2 := T.term_le_of_neg_translate (X - Y) (q + -p + (2 * l) • m) (n1 - power_growth_estimate_of_le_pow - m) (by rw [hp, hq]; module)
  have spe_100 := T.term_le_of_neg_translate (X + Y) (-q + -p + (2 * l) • m) (s + n1 + power_growth_estimate_of_le_pow - m) (by rw [hp, hq]; module)
  calc _ = ψ (X + l • s) * ψ (X + l • s) * ψ (Y + l • s) * ψ (Y + l • s) := by rw [sq]; ac_rfl
    _ ≤ _ := hm
    _ ≤ ψ 0 * ψ 0 * ψ (X - Y) * ψ (X + Y) := mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e1) e2) spe_100
    _ = _ := by ac_rfl
lemma EvenFourPointInequality.exists_uniform_fixed_space_bounds (T : EvenFourPointInequality (2 * l) φ ψ) (X Y : IntegralLieBracketBasis g) :
    ∃ s : IntegralLieBracketBasis g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 = (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 := by
  obtain ⟨s, hs⟩ := T.exists_shift_four_point_bound X Y
  exact ⟨s, le_antisymm hs (T.shifted_product_sq_le X Y s)⟩

lemma EvenFourPointInequality.exists_nonzero_unit_weight_parametrization (T : EvenFourPointInequality (2 * l) φ ψ) (hl : Odd l) (h0 : ∀ a, ψ a ≠ 0) (H : Subgroup Γˣ)
    (hc : ∀ c, Units.mk0 _ (h0 (l • c)) ∈ H) : ∃ D : ℕ, Odd D ∧ ∀ a, Units.mk0 _ (h0 a) ^ D ∈ H := by
  obtain ⟨k, hk⟩ := hl
  let p : IntegralLieBracketBasis g → Γˣ ⧸ H := fun a => QuotientGroup.mk (Units.mk0 _ (h0 a))
  have p1 : ∀ c, p (l • c) = 1 := fun c => (QuotientGroup.eq_one_iff _).2 (hc c)
  have p0 : p 0 = 1 := by simpa using p1 0
  obtain ⟨D, hD, hp⟩ := homogeneous_piece_bound_of_fg (fun a => Additive.ofMul (p a))
    (finite_range_of_local_constancy _ (N := 2 * l) (by omega) fun a n => by simp only [p, T.eve_101]) fun a => by
      obtain ⟨s, hs⟩ := T.exists_uniform_fixed_space_bounds ((-k) • a + l • a) ((-k) • a)
      have e1 : (-k) • a + l • a + (-k) • a = a := by rw [hk]; module
      have e2 : (-k) • a + l • a - (-k) • a = l • a := by module
      rw [e1, e2] at hs
      refine ⟨(-k) • a + l • a + l • s, (-k) • a + l • s, ?_⟩
      have : p a * p (l • a) * p 0 * p 0 = (p ((-k) • a + l • a + l • s) * p ((-k) • a + l • s)) ^ 2 := by
        simp only [p, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow]
        congr 1; ext; simpa using hs
      rw [p1, p0, mul_one, mul_one, mul_one] at this
      rw [this, ofMul_pow, ofMul_mul, two_smul, two_smul]
  refine ⟨D, hD, fun a => ?_⟩
  have := hp a
  rw [← ofMul_pow, ofMul_eq_zero] at this
  exact (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow]; exact this)

lemma EvenFourPointInequality.is_unit_of_specialized_block_matrix (T : EvenFourPointInequality (2 * l) φ ψ) (hl : Odd l) (h0 : ∀ a, ψ a ≠ 0) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, ∃ n : ℤ, ψ (l • c) ^ e = t ^ n) :
    ∃ D : ℕ, Odd D ∧ ∀ a, ∃ k : ℤ, ψ a ^ (D * e) = t ^ k := by
  obtain ⟨D, hD, hp⟩ := T.exists_nonzero_unit_weight_parametrization hl h0 ((Subgroup.zpowers (Units.mk0 t ht)).comap (powMonoidHom e)) fun c => by
    obtain ⟨n, hn⟩ := hc c
    exact ⟨n, by ext; simpa using hn.symm⟩
  refine ⟨D, hD, fun a => ?_⟩
  obtain ⟨k, hk⟩ := hp a
  refine ⟨k, ?_⟩
  have := congrArg Units.val hk
  rw [pow_mul]; simpa using this.symm

lemma EvenFourPointInequality.lie_word_functional_of_index_bounds (T : EvenFourPointInequality (2 * l) φ ψ) (hl : l ≠ 0) (h0 : ∀ a, ψ a ≠ 0) (hc : ∀ c, ψ (l • c) = 1)
    (a : IntegralLieBracketBasis g) : ψ a = 1 := by
  have z : ψ 0 = 1 := by simpa using hc 0
  have up : ∀ a, ψ a ≤ 1 := by
    obtain ⟨b, hb⟩ := valuation_le_of_norm_identity ψ (N := 2 * l) (by omega) T.eve_101
    have := T.shifted_product_sq_le b b 0
    rw [smul_zero, add_zero, sub_self, z, mul_one, mul_one, mul_one] at this
    have h3 : ψ b ^ 3 * ψ b ≤ 1 * ψ b := by
      rw [one_mul]; refine le_trans (le_of_eq ?_) (this.trans (hb _)); rw [← sq, ← pow_mul, ← pow_succ]
    have h4 := le_of_mul_le_mul_right h3 (zero_lt_iff.2 (h0 b))
    exact fun a => (hb a).trans ((pow_le_one_iff_of_nonneg zero_le' (by norm_num)).1 h4)
  have key : ∀ a, ∃ s, ∀ s', ψ (a + l • s') ≤ ψ (a + l • s) := fun a =>
    valuation_le_of_norm_identity (fun s => ψ (a + l • s)) (N := 2) (by norm_num) fun s n => by
      have : a + l • (s + (2 : ℤ) • n) = a + l • s + (2 * l) • n := by module
      rw [this, T.eve_101]
  choose s hs using key
  obtain ⟨b, hb⟩ := exists_min_of_periodic (fun a => ψ (a + l • s a)) hl fun a n => by
    apply le_antisymm
    · refine le_trans (le_of_eq ?_) (hs a (n + s (a + l • n))); congr 1; module
    · refine le_trans (le_of_eq ?_) (hs (a + l • n) (s a - n)); congr 1; module
  have hb1 : 1 ≤ ψ (b + l • s b) := by
    obtain ⟨r, hr⟩ := T.exists_shift_four_point_bound (b + l • s (b + b)) b
    have e1 : b + l • s (b + b) + b = b + b + l • s (b + b) := by module
    have e2 : b + l • s (b + b) - b = l • s (b + b) := by module
    have spe_100 : b + l • s (b + b) + l • r = b + l • (s (b + b) + r) := by module
    rw [e1, e2, spe_100, hc, z, mul_one, mul_one, mul_one] at hr
    have h3 : 1 * ψ (b + l • s b) ≤ ψ (b + l • s b) ^ 3 * ψ (b + l • s b) := by
      rw [one_mul]
      refine ((hb _).trans hr).trans (le_trans (pow_le_pow_left₀ zero_le' (mul_le_mul' (hs _ _) (hs _ _)) 2)
        (le_of_eq ?_))
      rw [← sq, ← pow_mul, ← pow_succ]
    have h4 := le_of_mul_le_mul_right h3 (zero_lt_iff.2 (h0 _))
    exact (one_le_pow_iff_of_nonneg zero_le' (by norm_num)).1 h4
  have h1 : ψ (a + l • s a) = 1 := le_antisymm (up _) (hb1.trans (hb a))
  have := T.shifted_product_sq_le (a + l • s a) (l • s a) 0
  rw [smul_zero, add_zero, add_zero, h1, hc, z, add_sub_cancel_right] at this
  refine le_antisymm (up a) ?_
  simp only [mul_one, one_pow] at this
  exact this.trans (mul_le_of_le_one_left' (up _))
end trop

end SiegelGeometry.ArithmeticMatrixTheory
