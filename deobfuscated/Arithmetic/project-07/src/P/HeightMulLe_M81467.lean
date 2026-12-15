module
public import P.BoundedDegreeValues_M35595

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

namespace exists_denominator_ne_zero_at_zero

section CommonModulusApproximation_1
variable {F : Type} [Field F] [NumberField F]

theorem ht_nonneg_of_number_field (c : F) : 0 ≤ ht c :=
  div_nonneg (Height.zero_le_logHeight₁ c) (Nat.cast_nonneg _)

theorem lie_word_height_nonneg (P : F[X][X]) : 0 ≤ height_1 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _

end CommonModulusApproximation_1

section Model
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def polynomial_transform_by_nat_and_scalar (N : ℕ) (e : F) (r : F[X]) : F[X] :=
  ∑ k ∈ Finset.range (r.natDegree + 1), C (r.coeff k) * (C e * X + 1) ^ k * X ^ (N - k)

theorem aeval_polynomial_transform {t x : K} {e : F} (hx : t * x = algebraMap F K e * t + 1) {N : ℕ}
    {r : F[X]} (hr : r.natDegree ≤ N) : aeval t (polynomial_transform_by_nat_and_scalar N e r) = t ^ N * aeval x r := by
  rw [aeval_eq_sum_range (p := r) x, Finset.mul_sum]
  simp only [polynomial_transform_by_nat_and_scalar, map_sum, map_mul, map_pow, map_add, aeval_C, aeval_X, map_one]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hr
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left, ← hx, Algebra.smul_def, pow_add, mul_pow]
  ring

def transformed_polynomial (P₀ : F[X][X]) (g : ℕ) (e : F) : F[X][X] :=
  X ^ P₀.natDegree + ∑ i ∈ Finset.range P₀.natDegree,
    C (polynomial_transform_by_nat_and_scalar (g * (P₀.natDegree - i)) e
      (P₀.coeff i * P₀.leadingCoeff ^ (P₀.natDegree - 1 - i))) * X ^ i

theorem monic_and_nat_degree_preserved (P₀ : F[X][X]) (g : ℕ) (e : F) :
    (transformed_polynomial P₀ g e).Monic ∧ (transformed_polynomial P₀ g e).natDegree = P₀.natDegree := by
  have hlt : (∑ i ∈ Finset.range P₀.natDegree, C (polynomial_transform_by_nat_and_scalar (g * (P₀.natDegree - i)) e
      (P₀.coeff i * P₀.leadingCoeff ^ (P₀.natDegree - 1 - i))) * X ^ i).degree <
      (P₀.natDegree : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.mp hi)
  have hm : (transformed_polynomial P₀ g e).Monic := monic_X_pow_add (by simpa using hlt)
  refine ⟨hm, ?_⟩
  unfold transformed_polynomial
  rw [natDegree_add_eq_left_of_degree_lt (by simpa using hlt), natDegree_X_pow]

theorem scaled_coeff_degree_le (P₀ : F[X][X]) {g : ℕ} (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P₀ g) {i : ℕ}
    (hi : i < P₀.natDegree) :
    (P₀.coeff i * P₀.leadingCoeff ^ (P₀.natDegree - 1 - i)).natDegree ≤ g * (P₀.natDegree - i) := by
  have h1 : (P₀.leadingCoeff ^ (P₀.natDegree - 1 - i)).natDegree ≤ (P₀.natDegree - 1 - i) * g :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (exists_weighted_homogeneous_monic_relation.2 _))
  have h2 : P₀.natDegree - i = (P₀.natDegree - 1 - i) + 1 := by omega
  refine natDegree_mul_le.trans ?_
  rw [h2]
  nlinarith [exists_weighted_homogeneous_monic_relation.2 i]

theorem adjoint_orbit_weight_relation {R : Type} [CommRing R] (t a : R) {g n i : ℕ} (hi : i < n) :
    t ^ (g * n) * a ^ (n - 1) = t ^ (g * (n - i)) * a ^ (n - 1 - i) * (t ^ g) ^ i * a ^ i := by
  obtain ⟨j, rfl⟩ : ∃ j, n = i + 1 + j := ⟨n - i - 1, by omega⟩
  rw [show i + 1 + j - 1 - i = j by omega, show i + 1 + j - i = j + 1 by omega,
    show i + 1 + j - 1 = i + j by omega, ← pow_mul]
  ring

theorem mul_pow_factorization {R : Type} [CommRing R] (t a y : R) {g n : ℕ} (hn : 0 < n) :
    (a * y * t ^ g) ^ n = t ^ (g * n) * a ^ (n - 1) * (a * y ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [show 0 + m + 1 - 1 = m by omega, pow_mul]
  ring

theorem transformed_polynomial_vanishes {t x y₀ : K} {e : F} (hx : t * x = algebraMap F K e * t + 1)
    {P₀ : F[X][X]} {g : ℕ} (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P₀ g) (hn : 0 < P₀.natDegree)
    (scaled_root_bound : P₀.eval₂ (aeval x : F[X] →ₐ[F] K).toRingHom y₀ = 0) :
    (transformed_polynomial P₀ g e).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom
      (aeval x P₀.leadingCoeff * y₀ * t ^ g) = 0 := by
  have key : (transformed_polynomial P₀ g e).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom
      (aeval x P₀.leadingCoeff * y₀ * t ^ g) = t ^ (g * P₀.natDegree) *
        aeval x P₀.leadingCoeff ^ (P₀.natDegree - 1) *
          P₀.eval₂ (aeval x : F[X] →ₐ[F] K).toRingHom y₀ := by
    rw [eval₂_eq_sum_range (p := P₀), Finset.sum_range_succ, mul_add, add_comm]
    simp only [transformed_polynomial, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_natDegree]
    congr 1
    · exact mul_pow_factorization _ _ _ hn
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [aeval_polynomial_transform hx (scaled_coeff_degree_le P₀ exists_weighted_homogeneous_monic_relation hi'), map_mul, map_pow,
        adjoint_orbit_weight_relation t (aeval x P₀.leadingCoeff) (g := g) hi']
      ring
  rw [key, scaled_root_bound, mul_zero]

theorem mul_eq_of_inverse_shift {t t₀ : K} {e : F} (ht : t * (t₀ - algebraMap F K e) = 1) :
    t * t₀ = algebraMap F K e * t + 1 := by
  linear_combination ht

theorem adjoin_eq_of_inverse_shift {t t₀ : K} {e : F} (ht : t * (t₀ - algebraMap F K e) = 1) :
    F⟮t⟯ = F⟮t₀⟯ := by
  have exc_101 : t ≠ 0 := left_ne_zero_of_mul_eq_one ht
  have h₀ : t₀ = algebraMap F K e + t⁻¹ := by
    field_simp
    linear_combination ht
  have h₁ : t = (t₀ - algebraMap F K e)⁻¹ := (eq_inv_of_mul_eq_one_left ht)
  apply le_antisymm
  · rw [adjoin_simple_le_iff, h₁]
    exact inv_mem (sub_mem (mem_adjoin_simple_self F t₀) (IntermediateField.algebraMap_mem _ e))
  · rw [adjoin_simple_le_iff, h₀]
    exact add_mem (IntermediateField.algebraMap_mem _ e) (inv_mem (mem_adjoin_simple_self F t))

theorem integral_family_transform {P₀ : F[X][X]} {t₀ y₀ t : K} {g : ℕ} {e : F}
    (hP₀ : IntegralProjectiveFamily P₀ t₀ y₀) (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P₀ g) (ht : t * (t₀ - algebraMap F K e) = 1) :
    IntegralProjectiveFamily (transformed_polynomial P₀ g e) t (aeval t₀ P₀.leadingCoeff * y₀ * t ^ g) := by
  have exc_101 : t ≠ 0 := left_ne_zero_of_mul_eq_one ht
  have hadj := adjoin_eq_of_inverse_shift ht
  have hP0 : P₀ ≠ 0 := fun h => by simpa [h] using hP₀.natDegree_pos
  have hα : aeval t₀ P₀.leadingCoeff ≠ 0 := fun h =>
    hP₀.transcendental ⟨_, leadingCoeff_ne_zero.mpr hP0, h⟩
  obtain ⟨-, h_loc_13468⟩ := monic_and_nat_degree_preserved P₀ g e
  refine ⟨fun h => hP₀.transcendental ?_, ?_,
    transformed_polynomial_vanishes (mul_eq_of_inverse_shift ht) exists_weighted_homogeneous_monic_relation hP₀.natDegree_pos hP₀.root,
    h_loc_13468 ▸ hP₀.natDegree_pos, ?_⟩
  · have h₀ : t₀ = algebraMap F K e + t⁻¹ := by
      field_simp
      linear_combination ht
    rw [h₀]
    exact (isIntegral_algebraMap.add h.inv.isIntegral).isAlgebraic
  · rw [eq_top_iff, ← hP₀.adjoin_eq, adjoin_le_iff]
    have hsub : F⟮t⟯ ≤ F⟮t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g⟯ :=
      adjoin_simple_le_iff.mpr (subset_adjoin F _ (by simp))
    have ht₀ : t₀ ∈ F⟮t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g⟯ :=
      hsub (hadj ▸ mem_adjoin_simple_self F t₀)
    have hy : aeval t₀ P₀.leadingCoeff * y₀ * t ^ g ∈ F⟮t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g⟯ :=
      subset_adjoin F _ (by simp)
    have hα' : aeval t₀ P₀.leadingCoeff ∈ F⟮t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g⟯ :=
      hsub (hadj ▸ algebra_adjoin_le_adjoin F {t₀} (aeval_mem_adjoin_singleton F t₀))
    have htm : t ∈ F⟮t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g⟯ := subset_adjoin F _ (by simp)
    rintro z (rfl | rfl)
    · exact ht₀
    · have hz : z = aeval t₀ P₀.leadingCoeff * z * t ^ g / (aeval t₀ P₀.leadingCoeff * t ^ g) := by
        field_simp
      have hq := div_mem hy (mul_mem hα' (pow_mem htm g))
      rwa [← hz] at hq
  · rw [h_loc_13468, hP₀.natDegree_eq, hadj]

theorem log_height_nat_cast_le_finrank_mul_log_2 {L : Type} [Field L] [NumberField L] (n : ℕ) :
    Height.logHeight₁ (n : L) ≤ finrank ℚ L * n := by
  have h : (n : L) = ∑ _i ∈ Finset.range n, (1 : L) := by simp
  rw [h]
  refine (Height.logHeight₁_sum_le _ _).trans ?_
  simp only [Height.logHeight₁_one, Finset.sum_const_zero, add_zero, Finset.card_range]
  rw [totalWeight_eq_finrank]
  gcongr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Real.log_le_sub_one_of_pos (by exact_mod_cast hn)).trans (by linarith)

theorem ht_nat_cast_le_log {L : Type} [Field L] [NumberField L] (n : ℕ) : ht (n : L) ≤ n := by
  have hd : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  rw [ht, div_le_iff₀ hd]
  linarith [log_height_nat_cast_le_finrank_mul_log_2 (L := L) n]

theorem polynomial_transform_degree_le {N : ℕ} (e : F) {r : F[X]} (hr : r.natDegree ≤ N) :
    (polynomial_transform_by_nat_and_scalar N e r).natDegree ≤ N := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hr
  have h1 : (C e * X + 1 : F[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
  refine (natDegree_mul_le).trans ?_
  refine (add_le_add ((natDegree_mul_le).trans (add_le_add (natDegree_C _).le
    (natDegree_pow_le.trans (Nat.mul_le_mul_left k h1)))) (natDegree_X_pow_le _)).trans ?_
  omega

theorem nat_degree_transform_coeff_le_1 {P₀ : F[X][X]} {g : ℕ} (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P₀ g)
    (e : F) (i : ℕ) :
    ((transformed_polynomial P₀ g e).coeff i).natDegree ≤ g * g := by
  simp only [transformed_polynomial, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h1 h2
  · omega
  · simp
  · rw [zero_add]
    refine (polynomial_transform_degree_le e (scaled_coeff_degree_le P₀ exists_weighted_homogeneous_monic_relation ‹_›)).trans ?_
    exact Nat.mul_le_mul_left g ((Nat.sub_le _ _).trans exists_weighted_homogeneous_monic_relation.1)
  · simp

end Model

section number_field_zeta_condition
variable {F : Type} [Field F] [NumberField F]

def witt_weight_bound (r : F[X]) (β : ℝ) : Prop := ∀ j, ht (r.coeff j) ≤ β

theorem height_zero : ht (0 : F) = 0 := by simp [ht]

theorem height_mul_le_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  simp only [ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (Nat.cast_nonneg _)

theorem hei_108 {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∑ i ∈ s, x i) ≤ Real.log s.card + ∑ i ∈ s, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sum_le s x
  rw [totalWeight_eq_finrank] at h
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith [mul_comm (Real.log s.card) (finrank ℚ F : ℝ)]

theorem witt_weight_bound_mul {r s : F[X]} {D x a b : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 3 ≤ x)
    (hD : 2 * D + 1 ≤ x) (hr : witt_weight_bound r (x ^ a * (1 + H))) (hs : witt_weight_bound s (x ^ b * (1 + H)))
    (hrd : r.natDegree ≤ D) (module_condition_of_valuation_and_aut : s.natDegree ≤ D) :
    witt_weight_bound (r * s) (x ^ (a + b + 2) * (1 + H)) := by
  intro j
  have hpos : (0 : ℝ) ≤ x ^ (a + b + 2) * (1 + H) := by positivity
  by_cases hj : j ≤ 2 * D
  · rw [coeff_mul]
    refine (hei_108 _ _).trans ?_
    refine (add_le_add le_rfl (Finset.sum_le_sum fun p _ =>
      (height_mul_le_2 _ _).trans (add_le_add (hr _) (hs _)))).trans ?_
    rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    have exh_100 : Real.log ((j + 1 : ℕ) : ℝ) ≤ (j + 1) * (1 + H) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ))
      push_cast at this ⊢
      nlinarith
    have log_height_nat_cast_le_finrank_mul : (j + 1) * (x ^ a + x ^ b + 1) ≤ x ^ (a + b + 2) := by
      have h1 : x ^ a ≤ x ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : x ^ b ≤ x ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 1 ≤ x ^ (a + b) := Nat.one_le_pow _ _ (by omega)
      have h4 : x ^ (a + b + 2) = x * (x * x ^ (a + b)) := by ring
      have h5 : j + 1 ≤ x := by omega
      rw [h4]
      calc (j + 1) * (x ^ a + x ^ b + 1) ≤ x * (3 * x ^ (a + b)) :=
            Nat.mul_le_mul h5 (by omega)
        _ ≤ x * (x * x ^ (a + b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx)
    have h_loc_20964 : ((j + 1 : ℕ) : ℝ) * ((x : ℝ) ^ a + (x : ℝ) ^ b + 1) ≤ (x : ℝ) ^ (a + b + 2) := by
      exact_mod_cast log_height_nat_cast_le_finrank_mul
    have h_loc_9798 : 0 ≤ 1 + H := by linarith
    push_cast at h_loc_20964 exh_100 ⊢
    have hm := mul_le_mul_of_nonneg_right h_loc_20964 h_loc_9798
    linarith [exh_100, hm]
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt (by omega)), height_zero]
    exact hpos

theorem witt_weight_bound_mono {r : F[X]} {x a b : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 1 ≤ x) (hab : a ≤ b)
    (hr : witt_weight_bound r (x ^ a * (1 + H))) : witt_weight_bound r (x ^ b * (1 + H)) := fun j =>
  (hr j).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hx) hab)
    (by linarith))

theorem witt_weight_bound_pow {r : F[X]} {d D x a : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 3 ≤ x)
    (hD : 2 * D + 1 ≤ x) (hr : witt_weight_bound r (x ^ a * (1 + H))) (hrd : r.natDegree ≤ d) :
    ∀ m, m * d ≤ D → d ≤ D → witt_weight_bound (r ^ m) (x ^ (m * (a + 2)) * (1 + H))
  | 0, _, _ => fun j => by
    rw [pow_zero, coeff_one]
    split_ifs
    · simp [ht]
      linarith
    · rw [height_zero]; positivity
  | m + 1, hm, hd => by
    rw [pow_succ, show (m + 1) * (a + 2) = m * (a + 2) + a + 2 by ring]
    exact witt_weight_bound_mul hH hx hD (witt_weight_bound_pow hH hx hD hr hrd m (by nlinarith) hd) hr
      (natDegree_pow_le.trans (by nlinarith)) (hrd.trans hd)

theorem weight_bound_constant_mul {r : F[X]} {c : F} {x a b : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 2 ≤ x)
    (hc : ht c ≤ x ^ a * (1 + H)) (hr : witt_weight_bound r (x ^ b * (1 + H))) :
    witt_weight_bound (C c * r) (x ^ (a + b + 1) * (1 + H)) := by
  intro j
  rw [coeff_C_mul]
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have h1 : (x : ℝ) ^ a ≤ x ^ (a + b) := pow_le_pow_right₀ hx1 (by omega)
  have h2 : (x : ℝ) ^ b ≤ x ^ (a + b) := pow_le_pow_right₀ hx1 (by omega)
  have h3 : (x : ℝ) ^ (a + b + 1) = x ^ (a + b) * x := pow_succ _ _
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have h0 : (0 : ℝ) ≤ x ^ (a + b) := by positivity
  have h_loc_9798 : 0 ≤ 1 + H := by linarith
  refine (height_mul_le_2 _ _).trans ((add_le_add hc (hr j)).trans ?_)
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_right h1 h_loc_9798, mul_le_mul_of_nonneg_right h2 h_loc_9798,
    mul_le_mul_of_nonneg_left hx' (mul_nonneg h0 h_loc_9798)]

theorem weight_bound_mul_pow {r : F[X]} {β : ℝ} (hβ : 0 ≤ β) (hr : witt_weight_bound r β) (n : ℕ) :
    witt_weight_bound (r * X ^ n) β := by
  intro j
  rw [coeff_mul_X_pow']
  split_ifs
  · exact hr _
  · rw [height_zero]; exact hβ

theorem weight_bound_sum {m x a : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 2 ≤ x) (hm : m ≤ x)
    (f : ℕ → F[X]) (hf : ∀ k ∈ Finset.range m, witt_weight_bound (f k) (x ^ a * (1 + H))) :
    witt_weight_bound (∑ k ∈ Finset.range m, f k) (x ^ (a + 2) * (1 + H)) := by
  intro j
  rw [finsetSum_coeff]
  refine (hei_108 _ _).trans ?_
  refine (add_le_add le_rfl (Finset.sum_le_sum fun k hk => hf k hk j)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h_loc_9798 : 0 ≤ 1 + H := by linarith
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hm' : (m : ℝ) ≤ x := by exact_mod_cast hm
  have exh_100 : Real.log m ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast h : (0 : ℝ) < m)]
  have h1 : (1 : ℝ) ≤ x ^ a := one_le_pow₀ (by linarith)
  have h3 : (x : ℝ) ^ (a + 2) = x ^ a * x * x := by ring
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rw [h3]
  have hA : (1 : ℝ) ≤ x ^ a * (1 + H) := by nlinarith
  have f1 : (m : ℝ) * (x ^ a * (1 + H)) ≤ x * (x ^ a * (1 + H)) :=
    mul_le_mul_of_nonneg_right hm' (by linarith)
  have f2 : (m : ℝ) ≤ x * (x ^ a * (1 + H)) := by nlinarith
  have map_ring_bifiltration_exp_mul_exp : 2 * (x * (x ^ a * (1 + H))) ≤ x * (x * (x ^ a * (1 + H))) :=
    mul_le_mul_of_nonneg_right hx' (by positivity)
  have e1 : (x : ℝ) ^ a * x * x * (1 + H) = x * (x * (x ^ a * (1 + H))) := by ring
  rw [e1]
  linarith

theorem weight_bound_linear_polynomial {e x : ℕ} {H : ℝ} (hH : 0 ≤ H) (he : e ≤ x) :
    witt_weight_bound (C (e : F) * X + 1) (x ^ 1 * (1 + H)) := by
  have hx : ((e : ℕ) : ℝ) ≤ x ^ 1 * (1 + H) := by
    have : ((e : ℕ) : ℝ) ≤ x := by exact_mod_cast he
    nlinarith
  have h0 : (0 : ℝ) ≤ x ^ 1 * (1 + H) := by positivity
  intro j
  rw [coeff_add, coeff_C_mul_X, coeff_one]
  split_ifs
  · omega
  · simpa using (ht_nat_cast_le_log e).trans hx
  · simpa [ht] using h0
  · simpa [ht] using h0

theorem witt_weight_bound_transform {r : F[X]} {N e x a : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 3 ≤ x)
    (hD : 2 * N + 1 ≤ x) (he : e ≤ x) (hN : 1 ≤ N) (hr : witt_weight_bound r (x ^ a * (1 + H)))
    (hrd : r.natDegree ≤ N) : witt_weight_bound (polynomial_transform_by_nat_and_scalar N (e : F) r) (x ^ (a + 3 * N + 3) * (1 + H)) := by
  unfold polynomial_transform_by_nat_and_scalar
  refine weight_bound_sum (a := a + 3 * N + 1) hH (by omega) (by omega) _ fun k hk => ?_
  have hk' : k ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hrd
  have coefficient_linear_map_3 := weight_bound_linear_polynomial (F := F) hH he (H := H)
  have ten_101 := witt_weight_bound_pow hH hx hD coefficient_linear_map_3 ((natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))) k (by omega) hN
  have h_exists_94 := witt_weight_bound_mono hH (by omega) (show k * (1 + 2) ≤ 3 * N by omega) ten_101
  have hC := weight_bound_constant_mul hH (by omega) (hr k) h_exists_94
  rw [show a + 3 * N + 1 = a + 3 * N + 1 from rfl]
  exact weight_bound_mul_pow (by positivity) hC _

theorem coeff_height_le_binary_height (P₀ : F[X][X]) (i j : ℕ) :
    ht ((P₀.coeff i).coeff j) ≤ height_1 P₀ := by
  by_cases hi : i ∈ P₀.support
  · by_cases hj : j ∈ (P₀.coeff i).support
    · refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j ∈ (P₀.coeff i).support,
        ht ((P₀.coeff i).coeff j)) (fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _) hi)
      exact Finset.single_le_sum (f := fun j => ht ((P₀.coeff i).coeff j))
        (fun _ _ => ht_nonneg_of_number_field _) hj
    · rw [notMem_support_iff.mp hj, height_zero]
      exact lie_word_height_nonneg P₀
  · rw [notMem_support_iff.mp hi, coeff_zero, height_zero]
    exact lie_word_height_nonneg P₀

end number_field_zeta_condition

end exists_denominator_ne_zero_at_zero

end Corollaries_1.Curves_1
