module
public import P.TorsionValue_M53530
import Mathlib.LinearAlgebra.CrossProduct

@[expose] public section

namespace Corollaries_1

open Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private def weierstrass_index (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem weierstrass_degree_bound_eq_index : weierstrass_degree_bound_1 = weierstrass_index 160 := rfl

private theorem weierstrass_index_mono {k l : ℕ} (h : k ≤ l) : weierstrass_index k ≤ weierstrass_index l :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

omit [Fact p.Prime] in
private theorem ten_million_le_of_degree_bound (hp : weierstrass_degree_bound_1 ≤ p) : 10000000000 ≤ p := by
  have abv_100 : (10000000000 : ℕ) ≤ weierstrass_index 6 := by unfold weierstrass_index; norm_num
  rw [weierstrass_degree_bound_eq_index] at hp
  exact abv_100.trans ((weierstrass_index_mono (by norm_num)).trans hp)

omit [Fact p.Prime] in
private theorem double_pow_lt_prime (hp : weierstrass_degree_bound_1 ≤ p) {N : ℕ} (hN : N ≤ 144) :
    (N + 1) ^ 2 ^ N < p := by
  have h1 : (N + 1) ^ 2 ^ N < (2 ^ 16) ^ 2 ^ N :=
    Nat.pow_lt_pow_left (by omega) (by positivity)
  have h2 : (2 ^ 16) ^ 2 ^ N = weierstrass_index (N + 4) := by
    unfold weierstrass_index
    rw [← pow_mul, pow_add, mul_comm (2 ^ N)]
    norm_num
  rw [weierstrass_degree_bound_eq_index] at hp
  exact lt_of_lt_of_le (h2 ▸ h1) ((weierstrass_index_mono (by omega)).trans hp)

private theorem two_ne_zero' (h_le_3883 : 8 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

private theorem add_char_ne_zero {K : Type} [Field K] (ψ : AddChar (ZMod p) K) (x : ZMod p) :
    ψ x ≠ 0 := by
  intro h
  have := ψ.map_add_eq_mul x (-x)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at this
  exact one_ne_zero this

private theorem fourier_coeff_zero_of_sum_zero {K : Type} [Field K] (ψ : AddChar (ZMod p) K)
    (hψ : ψ ≠ 1) (S : Finset (ZMod p)) (d : ZMod p → K)
    (h : ∀ x : ZMod p, ∑ f ∈ S, d f * ψ (f * x) = 0) : ∀ f ∈ S, d f = 0 := by
  classical
  have hinj : Function.Injective (fun f : ZMod p => (ψ.mulShift f).toMonoidHom) := by
    intro a b hab
    apply AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ)
    exact AddChar.toMonoidHomEquiv.injective hab
  have hli := (linearIndependent_monoidHom (Multiplicative (ZMod p)) K).comp _ hinj
  intro f hf
  refine linearIndependent_iff'.1 hli S d ?_ f hf
  funext x
  simpa [Finset.sum_apply, AddChar.mulShift_apply] using h (Multiplicative.toAdd x)

private theorem quadratic_polynomial_ne_zero {e₂ e₁ e₀ : ZMod p} (h : e₂ ≠ 0 ∨ e₁ ≠ 0 ∨ e₀ ≠ 0) :
    (Polynomial.C e₂ * Polynomial.X ^ 2 + Polynomial.C e₁ * Polynomial.X +
      Polynomial.C e₀ : Polynomial (ZMod p)) ≠ 0 := by
  intro h0
  have com_109 := congrArg (Polynomial.coeff · 0) h0
  have shifted_commutator_sandwich_eq_zero := congrArg (Polynomial.coeff · 1) h0
  have mul_106 := congrArg (Polynomial.coeff · 2) h0
  simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at com_109 shifted_commutator_sandwich_eq_zero mul_106
  rcases h with h | h | h <;> contradiction

private theorem card_quadratic_roots_le_two_2 {e₂ e₁ e₀ : ZMod p} (h : e₂ ≠ 0 ∨ e₁ ≠ 0 ∨ e₀ ≠ 0)
    (S : Finset (ZMod p)) (hS : ∀ x ∈ S, e₂ * x ^ 2 + e₁ * x + e₀ = 0) : S.card ≤ 2 := by
  classical
  have hP := quadratic_polynomial_ne_zero h
  have hsub : S ⊆ (Polynomial.C e₂ * Polynomial.X ^ 2 + Polynomial.C e₁ * Polynomial.X +
      Polynomial.C e₀ : Polynomial (ZMod p)).roots.toFinset := by
    intro x hx
    refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP).2 ?_)
    change Polynomial.eval x _ = 0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact hS x hx
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans Polynomial.natDegree_quadratic_le))

private theorem linear_independent_of_local_matrix (D : Finset (Fin 3 → ZMod p)) (hD : ∀ d ∈ D, d ≠ 0)
    (hp : 2 * D.card + 3 < p) (h2 : (2 : ZMod p) ≠ 0) :
    ∃ η ζ : Fin 3 → ZMod p, η ⬝ᵥ η = 0 ∧ ζ ⬝ᵥ ζ = 0 ∧ η ⬝ᵥ ζ = 1 ∧ ∀ d ∈ D, d ⬝ᵥ η ≠ 0 := by
  classical
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  have hfac : ∀ d ∈ D, (Polynomial.C (d ⬝ᵥ ![-a, -b, 1]) * Polynomial.X ^ 2 +
      Polynomial.C (d ⬝ᵥ ![-2 * b, 2 * a, 0]) * Polynomial.X +
      Polynomial.C (d ⬝ᵥ ![a, b, 1]) : Polynomial (ZMod p)) ≠ 0 := by
    intro d hd
    apply quadratic_polynomial_ne_zero
    by_contra hcon
    push Not at hcon
    obtain ⟨e2, e1, e0⟩ := hcon
    rw [vec3_dotProduct] at e2 e1 e0
    simp only [Matrix.cons_val] at e2 e1 e0
    have com_109 : 2 * d 0 = 0 := by linear_combination (-a) * e0 + a * e2 + b * e1 + 2 * d 0 * hab
    have shifted_commutator_sandwich_eq_zero : 2 * d 1 = 0 := by linear_combination (-a) * e1 - b * e0 + b * e2 + 2 * d 1 * hab
    have mul_106 : 2 * d 2 = 0 := by linear_combination e0 + e2
    apply hD d hd
    funext i
    fin_cases i
    · exact (mul_eq_zero.1 com_109).resolve_left h2
    · exact (mul_eq_zero.1 shifted_commutator_sandwich_eq_zero).resolve_left h2
    · exact (mul_eq_zero.1 mul_106).resolve_left h2
  have hq : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod p)) ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.coeff · 0) h
    simp [Polynomial.coeff_X_pow] at h0
  let P : Polynomial (ZMod p) := (Polynomial.X ^ 2 + 1) *
    ∏ d ∈ D, (Polynomial.C (d ⬝ᵥ ![-a, -b, 1]) * Polynomial.X ^ 2 +
      Polynomial.C (d ⬝ᵥ ![-2 * b, 2 * a, 0]) * Polynomial.X + Polynomial.C (d ⬝ᵥ ![a, b, 1]))
  have hP : P ≠ 0 := mul_ne_zero hq (Finset.prod_ne_zero_iff.2 hfac)
  have exists_weighted_homogeneous_monic_relation : P.natDegree ≤ 2 + 2 * D.card := by
    refine (Polynomial.natDegree_mul_le).trans (add_le_add ?_ ?_)
    · compute_degree
    · refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc _ ≤ ∑ _d ∈ D, 2 := Finset.sum_le_sum fun d _ => Polynomial.natDegree_quadratic_le
        _ = 2 * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨r, hr⟩ : ∃ r : ZMod p, r ∉ P.roots.toFinset := by
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ : Finset (ZMod p)).card ≤ P.roots.toFinset.card :=
      Finset.card_le_card fun u _ => hcon u
    have h2' : P.roots.toFinset.card ≤ P.natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
    rw [Finset.card_univ, ZMod.card] at h1
    omega
  have exi_115 : P.eval r ≠ 0 := fun h => hr (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP).2 h))
  simp only [P, Polynomial.eval_mul, Polynomial.eval_prod] at exi_115
  obtain ⟨h_lt_42, h_loc_17698⟩ := mul_ne_zero_iff.1 exi_115
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at h_lt_42
  have hN : (2 * (1 + r ^ 2) ^ 2 : ZMod p) ≠ 0 :=
    mul_ne_zero h2 (pow_ne_zero _ (by rwa [add_comm]))
  refine ⟨![a * (1 - r ^ 2) - 2 * b * r, 2 * a * r + b * (1 - r ^ 2), 1 + r ^ 2],
    (2 * (1 + r ^ 2) ^ 2)⁻¹ • ![-(a * (1 - r ^ 2) - 2 * b * r), -(2 * a * r + b * (1 - r ^ 2)),
      1 + r ^ 2], ?_, ?_, ?_, fun d hd => ?_⟩
  · rw [vec3_dotProduct]
    simp only [Matrix.cons_val]
    linear_combination (1 + r ^ 2) ^ 2 * hab
  · rw [smul_dotProduct, dotProduct_smul, vec3_dotProduct]
    simp only [Matrix.cons_val, smul_eq_mul]
    linear_combination (2 * (1 + r ^ 2) ^ 2)⁻¹ * (2 * (1 + r ^ 2) ^ 2)⁻¹ * (1 + r ^ 2) ^ 2 * hab
  · rw [dotProduct_smul, vec3_dotProduct]
    simp only [Matrix.cons_val, smul_eq_mul]
    have : (a * (1 - r ^ 2) - 2 * b * r) * -(a * (1 - r ^ 2) - 2 * b * r) +
        (2 * a * r + b * (1 - r ^ 2)) * -(2 * a * r + b * (1 - r ^ 2)) +
        (1 + r ^ 2) * (1 + r ^ 2) = 2 * (1 + r ^ 2) ^ 2 := by
      linear_combination (-(1 + r ^ 2) ^ 2) * hab
    rw [this, inv_mul_cancel₀ hN]
  · have := Finset.prod_ne_zero_iff.1 h_loc_17698 d hd
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at this
    convert this using 1
    simp only [vec3_dotProduct, Matrix.cons_val]
    ring

private theorem fiber_entry_alternatives {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : J.trace = 0)
    {g : SL(2, ZMod p)} (hg : g ∈ special_linear_fiber J) :
    (J 1 0 * g 0 1 = J 0 1 * g 1 0 ∧ J 1 0 * g 1 1 = J 1 0 * g 0 0 - 2 * J 0 0 * g 1 0) ∨
      (J 1 0 * g 0 1 = -2 * J 0 0 * g 0 0 - J 0 1 * g 1 0 ∧
        J 1 0 * g 1 1 = -(J 1 0 * g 0 0)) := by
  rw [Matrix.trace_fin_two] at blo_104
  have h_loc_5274 : J 1 1 = -J 0 0 := by linear_combination blo_104
  unfold special_linear_fiber at hg
  rcases (Finset.mem_filter.1 hg).2 with h | h
  · left
    have e0 := congrFun (congrFun h 0) 0
    have e1 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e0 e1
    rw [h_loc_5274] at e1
    exact ⟨by linear_combination e0, by linear_combination e1⟩
  · right
    have e0 := congrFun (congrFun h 0) 0
    have e1 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at e0 e1
    rw [h_loc_5274] at e1
    exact ⟨by linear_combination e0, by linear_combination e1⟩

private theorem fiber_quadratic_alternatives {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : J.trace = 0)
    {g : SL(2, ZMod p)} (hg : g ∈ special_linear_fiber J) :
    (J 1 0 * g 0 0 - J 0 0 * g 1 0) ^ 2 - (J 0 0 ^ 2 + J 0 1 * J 1 0) * g 1 0 ^ 2 = J 1 0 ^ 2 ∨
      (J 1 0 * g 0 0 - J 0 0 * g 1 0) ^ 2 - (J 0 0 ^ 2 + J 0 1 * J 1 0) * g 1 0 ^ 2 =
        -J 1 0 ^ 2 := by
  have dif_105 := g.2
  rw [Matrix.det_fin_two] at dif_105
  rcases fiber_entry_alternatives blo_104 hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    linear_combination (J 1 0) ^ 2 * dif_105 - J 1 0 * g 0 0 * h2 + J 1 0 * g 1 0 * h1
  · right
    linear_combination -(J 1 0) ^ 2 * dif_105 + J 1 0 * g 0 0 * h2 - J 1 0 * g 1 0 * h1

private theorem fiber_eq_of_first_column {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : J.trace = 0)
    (h_loc_9291 : J 1 0 ≠ 0) (h2 : (2 : ZMod p) ≠ 0) {g₁ g₂ : SL(2, ZMod p)}
    (h₁ : g₁ ∈ special_linear_fiber J) (h₂ : g₂ ∈ special_linear_fiber J) (ha : g₁ 0 0 = g₂ 0 0)
    (hc : g₁ 1 0 = g₂ 1 0) : g₁ = g₂ := by
  have hd₁ := g₁.2
  have hd₂ := g₂.2
  rw [Matrix.det_fin_two] at hd₁ hd₂
  rw [← ha, ← hc] at hd₂
  have h_loc_6512 : ∀ {x y : ZMod p}, 2 * J 1 0 = x - y → x = y → False := fun hxy h => by
    rw [h, sub_self] at hxy
    exact mul_ne_zero h2 h_loc_9291 hxy
  have key : g₁ 0 1 = g₂ 0 1 ∧ g₁ 1 1 = g₂ 1 1 := by
    rcases fiber_entry_alternatives blo_104 h₁ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases fiber_entry_alternatives blo_104 h₂ with ⟨evr_100, blm_100⟩ | ⟨evr_100, blm_100⟩ <;> simp only [← ha, ← hc] at evr_100 blm_100
    · exact ⟨mul_left_cancel₀ h_loc_9291 (by rw [a1, evr_100]), mul_left_cancel₀ h_loc_9291 (by rw [a2, blm_100])⟩
    · exfalso
      have : 2 * J 1 0 = 0 := by
        linear_combination (-J 1 0) * hd₁ + (-J 1 0) * hd₂ + g₁ 0 0 * a2 + g₁ 0 0 * blm_100 -
          g₁ 1 0 * a1 - g₁ 1 0 * evr_100
      exact mul_ne_zero h2 h_loc_9291 this
    · exfalso
      have : 2 * J 1 0 = 0 := by
        linear_combination (-J 1 0) * hd₁ + (-J 1 0) * hd₂ + g₁ 0 0 * a2 + g₁ 0 0 * blm_100 -
          g₁ 1 0 * a1 - g₁ 1 0 * evr_100
      exact mul_ne_zero h2 h_loc_9291 this
    · exact ⟨mul_left_cancel₀ h_loc_9291 (by rw [a1, evr_100]), mul_left_cancel₀ h_loc_9291 (by rw [a2, blm_100])⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hc, key.1, key.2]

private theorem neg_mem_special_linear_fiber_1 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ special_linear_fiber J) : -g ∈ special_linear_fiber J := by
  unfold special_linear_fiber at hg ⊢
  rw [Finset.mem_filter] at hg ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases hg.2 with h | h
  · left
    simp [h]
  · right
    simp [h]


private theorem nontriangular_fiber_bound {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : J.trace = 0)
    (hD : J 0 0 ^ 2 + J 0 1 * J 1 0 ≠ 0) (h_loc_9291 : J 1 0 ≠ 0) (h2 : (2 : ZMod p) ≠ 0)
    {s : Finset SL(2, ZMod p)} (hs : s ⊆ special_linear_fiber J) (aev_102 : ∀ g ∈ s, g 1 0 ≠ 0)
    {B e : ZMod p} (hB : B ≠ 0) (he : e ≠ 0) (f : ZMod p) :
    (s.filter fun g => (2 * g 0 0 * B - 2 * e) / g 1 0 = f).card ≤ 4 := by
  classical
  have hmem : ∀ g ∈ s.filter fun g => (2 * g 0 0 * B - 2 * e) / g 1 0 = f,
      g ∈ special_linear_fiber J ∧ 2 * g 0 0 * B - 2 * e = f * g 1 0 := by
    intro g hg
    rw [Finset.mem_filter] at hg
    refine ⟨hs hg.1, ?_⟩
    rw [← hg.2, div_mul_cancel₀ _ (aev_102 g hg.1)]
  have hinj : Set.InjOn (fun g : SL(2, ZMod p) => g 1 0)
      (s.filter fun g => (2 * g 0 0 * B - 2 * e) / g 1 0 = f) := by
    intro g hg g' hg' hcc
    obtain ⟨hn, hl⟩ := hmem g hg
    obtain ⟨hn', hl'⟩ := hmem g' hg'
    simp only at hcc
    have ha : g 0 0 = g' 0 0 := by
      rw [hcc] at hl
      have : (2 * B) * g 0 0 = (2 * B) * g' 0 0 := by linear_combination hl - hl'
      exact mul_left_cancel₀ (mul_ne_zero h2 hB) this
    exact fiber_eq_of_first_column blo_104 h_loc_9291 h2 hn hn' ha hcc
  set w := J 1 0 * f - 2 * B * J 0 0 with hw
  set D := J 0 0 ^ 2 + J 0 1 * J 1 0 with h_arg_1973
  have hnz : w ^ 2 - 4 * B ^ 2 * D ≠ 0 ∨ 4 * e * J 1 0 * w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h4 : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have hw0 : w = 0 := by
      rcases mul_eq_zero.1 hcon.2 with h | h
      · exfalso
        exact mul_ne_zero (mul_ne_zero h4 he) h_loc_9291 h
      · exact h
    rw [hw0] at hcon
    have : -(4 * B ^ 2) * D = 0 := by linear_combination hcon.1
    exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero h4 (pow_ne_zero 2 hB))) hD this
  have scaled_root_bound : ∀ g ∈ s.filter fun g => (2 * g 0 0 * B - 2 * e) / g 1 0 = f,
      (w ^ 2 - 4 * B ^ 2 * D) * g 1 0 ^ 2 + 4 * e * J 1 0 * w * g 1 0 +
          (4 * J 1 0 ^ 2 * e ^ 2 - 4 * B ^ 2 * J 1 0 ^ 2) = 0 ∨
        (w ^ 2 - 4 * B ^ 2 * D) * g 1 0 ^ 2 + 4 * e * J 1 0 * w * g 1 0 +
          (4 * J 1 0 ^ 2 * e ^ 2 + 4 * B ^ 2 * J 1 0 ^ 2) = 0 := by
    intro g hg
    obtain ⟨hn, hl⟩ := hmem g hg
    rcases fiber_quadratic_alternatives blo_104 hn with hc | hc
    · left
      linear_combination (4 * B ^ 2) * hc - J 1 0 * (J 1 0 * (f * g 1 0 + 2 * e) -
        2 * B * J 0 0 * g 1 0 + 2 * B * (J 1 0 * g 0 0 - J 0 0 * g 1 0)) * hl
    · right
      linear_combination (4 * B ^ 2) * hc - J 1 0 * (J 1 0 * (f * g 1 0 + 2 * e) -
        2 * B * J 0 0 * g 1 0 + 2 * B * (J 1 0 * g 0 0 - J 0 0 * g 1 0)) * hl
  rw [← Finset.card_image_of_injOn hinj]
  set T := (s.filter fun g => (2 * g 0 0 * B - 2 * e) / g 1 0 = f).image fun g => g 1 0
  have hT : T ⊆ T.filter (fun x => (w ^ 2 - 4 * B ^ 2 * D) * x ^ 2 + 4 * e * J 1 0 * w * x +
        (4 * J 1 0 ^ 2 * e ^ 2 - 4 * B ^ 2 * J 1 0 ^ 2) = 0) ∪
      T.filter (fun x => (w ^ 2 - 4 * B ^ 2 * D) * x ^ 2 + 4 * e * J 1 0 * w * x +
        (4 * J 1 0 ^ 2 * e ^ 2 + 4 * B ^ 2 * J 1 0 ^ 2) = 0) := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
    rcases scaled_root_bound g hg with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h⟩)
  have h_loc_10360 : ∀ e₀ : ZMod p, w ^ 2 - 4 * B ^ 2 * D ≠ 0 ∨ 4 * e * J 1 0 * w ≠ 0 ∨ e₀ ≠ 0 :=
    fun _ => hnz.elim Or.inl fun h => Or.inr (Or.inl h)
  refine (Finset.card_le_card hT).trans ((Finset.card_union_le _ _).trans ?_)
  have shifted_commutator_sandwich_eq_zero := card_quadratic_roots_le_two_2 (h_loc_10360 (4 * J 1 0 ^ 2 * e ^ 2 - 4 * B ^ 2 * J 1 0 ^ 2))
    (T.filter (fun x => (w ^ 2 - 4 * B ^ 2 * D) * x ^ 2 + 4 * e * J 1 0 * w * x +
      (4 * J 1 0 ^ 2 * e ^ 2 - 4 * B ^ 2 * J 1 0 ^ 2) = 0)) fun x hx => (Finset.mem_filter.1 hx).2
  have mul_106 := card_quadratic_roots_le_two_2 (h_loc_10360 (4 * J 1 0 ^ 2 * e ^ 2 + 4 * B ^ 2 * J 1 0 ^ 2))
    (T.filter (fun x => (w ^ 2 - 4 * B ^ 2 * D) * x ^ 2 + 4 * e * J 1 0 * w * x +
      (4 * J 1 0 ^ 2 * e ^ 2 + 4 * B ^ 2 * J 1 0 ^ 2) = 0)) fun x hx => (Finset.mem_filter.1 hx).2
  omega

private theorem fiber_bound_of_neg_disjoint {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : J.trace = 0)
    (h_loc_9291 : J 1 0 ≠ 0) (h2 : (2 : ZMod p) ≠ 0) {s : Finset SL(2, ZMod p)}
    (hs : s ⊆ special_linear_fiber J) (hsg : ∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s)
    {V : Finset (Fin 3 → ZMod p)} {ν : ZMod p} (hν : ν ≠ 0) (h_mem_813 : ∀ v ∈ V, v ⬝ᵥ v = ν)
    {η : Fin 3 → ZMod p}
    (hgen : ∀ v ∈ V, ∀ v' ∈ V, ∀ κ : ZMod p, κ ^ 4 = 1 → v' - κ • v ≠ 0 →
      (v' - κ • v) ⬝ᵥ η ≠ 0)
    {B : ZMod p} {g g' : SL(2, ZMod p)} {v v' : Fin 3 → ZMod p} (hg : g ∈ s) (hg' : g' ∈ s)
    (wed_100 : v ∈ V) (hv' : v' ∈ V)
    (hα : (2 * g 0 0 * B - 2 * (v ⬝ᵥ η)) / g 1 0 = (2 * g' 0 0 * B - 2 * (v' ⬝ᵥ η)) / g' 1 0)
    (hr : -g 0 0 / g 1 0 = -g' 0 0 / g' 1 0) : g = g' ∧ v = v' := by
  obtain ⟨hc, hng⟩ := hsg g hg
  obtain ⟨hc', -⟩ := hsg g' hg'
  rw [div_eq_div_iff hc hc'] at hα hr
  have hac : g 0 0 * g' 1 0 = g' 0 0 * g 1 0 := by linear_combination -hr
  have h_loc_9050 : (v' ⬝ᵥ η) * g 1 0 = (v ⬝ᵥ η) * g' 1 0 := by
    have : 2 * ((v' ⬝ᵥ η) * g 1 0 - (v ⬝ᵥ η) * g' 1 0) = 0 := by
      linear_combination hα - 2 * B * hac
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
  have hJ2 : J 1 0 ^ 2 ≠ 0 := pow_ne_zero 2 h_loc_9291
  have hsq : g' 1 0 ^ 2 = g 1 0 ^ 2 ∨ g' 1 0 ^ 2 = -g 1 0 ^ 2 := by
    have hk : g' 1 0 ^ 2 * ((J 1 0 * g 0 0 - J 0 0 * g 1 0) ^ 2 -
        (J 0 0 ^ 2 + J 0 1 * J 1 0) * g 1 0 ^ 2) = g 1 0 ^ 2 * ((J 1 0 * g' 0 0 -
        J 0 0 * g' 1 0) ^ 2 - (J 0 0 ^ 2 + J 0 1 * J 1 0) * g' 1 0 ^ 2) := by
      linear_combination J 1 0 * (g' 1 0 * (J 1 0 * g 0 0 - J 0 0 * g 1 0) +
        g 1 0 * (J 1 0 * g' 0 0 - J 0 0 * g' 1 0)) * hac
    rcases fiber_quadratic_alternatives blo_104 (hs hg) with h1 | h1 <;>
      rcases fiber_quadratic_alternatives blo_104 (hs hg') with h_loc_21736 | h_loc_21736 <;> rw [h1, h_loc_21736] at hk
    · exact Or.inl (mul_right_cancel₀ hJ2 hk)
    · exact Or.inr (mul_right_cancel₀ hJ2 (by linear_combination hk))
    · exact Or.inr (mul_right_cancel₀ hJ2 (by linear_combination -hk))
    · exact Or.inl (mul_right_cancel₀ hJ2 (by linear_combination -hk))
  have h_le_1043 : (g' 1 0 / g 1 0) ^ 4 = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 4 hc)]
    have finite_prime_condition_of_max_valuation_diff : ∀ x : ZMod p, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
    rw [finite_prime_condition_of_max_valuation_diff, finite_prime_condition_of_max_valuation_diff]
    rcases hsq with h | h <;> rw [h]
    ring
  have hu : v' - (g' 1 0 / g 1 0) • v = 0 := by
    by_contra eva_108
    apply hgen v wed_100 v' hv' _ h_le_1043 eva_108
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    field_simp
    linear_combination h_loc_9050
  have h_loc_23247 : v' = (g' 1 0 / g 1 0) • v := sub_eq_zero.1 hu
  have h_loc_17468 : g' 1 0 ^ 2 = g 1 0 ^ 2 := by
    have h := h_mem_813 v' hv'
    rw [h_loc_23247, smul_dotProduct, dotProduct_smul, h_mem_813 v wed_100, smul_eq_mul, smul_eq_mul] at h
    have : ((g' 1 0 / g 1 0) ^ 2 - 1) * ν = 0 := by linear_combination h
    have hk := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hν)
    rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hc)] at hk
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h_loc_17468 with h | h
  · have ha : g 0 0 = g' 0 0 := by
      rw [h] at hac
      exact mul_right_cancel₀ hc hac
    refine ⟨fiber_eq_of_first_column blo_104 h_loc_9291 h2 (hs hg) (hs hg') ha h.symm, ?_⟩
    rw [h_loc_23247, h, div_self hc, one_smul]
  · exfalso
    have ha : g' 0 0 = -g 0 0 := by
      rw [h] at hac
      have : (g' 0 0 + g 0 0) * g 1 0 = 0 := by linear_combination -hac
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_right hc)
    have hneg : g' = -g := fiber_eq_of_first_column blo_104 h_loc_9291 h2 (hs hg') (neg_mem_special_linear_fiber_1 (hs hg))
      (by simp [ha]) (by simp [h])
    exact hng (hneg ▸ hg')

private theorem cross_product_dot_identities {η ζ : Fin 3 → ZMod p} (h_arg_14403 : η ⬝ᵥ η = 0) (h_arg_11223 : ζ ⬝ᵥ ζ = 0)
    (h_arg_3075 : η ⬝ᵥ ζ = 1) (B σ t : ZMod p) :
    (B • ζ + σ • η + t • crossProduct η ζ) ⬝ᵥ (B • ζ + σ • η + t • crossProduct η ζ) =
      2 * B * σ - t ^ 2 ∧ (B • ζ + σ • η + t • crossProduct η ζ) ⬝ᵥ η = B := by
  have h_loc_17641 : crossProduct η ζ ⬝ᵥ crossProduct η ζ = -1 := by
    rw [cross_dot_cross, h_arg_14403, h_arg_11223, dotProduct_comm ζ η, h_arg_3075]
    ring
  have h1 : η ⬝ᵥ crossProduct η ζ = 0 := dot_self_cross η ζ
  have h2 : ζ ⬝ᵥ crossProduct η ζ = 0 := dot_cross_self η ζ
  have h_loc_21736 : crossProduct η ζ ⬝ᵥ η = 0 := by rw [dotProduct_comm]; exact h1
  have h2' : crossProduct η ζ ⬝ᵥ ζ = 0 := by rw [dotProduct_comm]; exact h2
  have h_loc_24313 : ζ ⬝ᵥ η = 1 := by rw [dotProduct_comm]; exact h_arg_3075
  constructor
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      h_arg_14403, h_arg_11223, h_loc_17641, h1, h2, h_loc_21736, h2', h_arg_3075, h_loc_24313]
    ring
  · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, h_arg_14403, h_loc_21736, h_loc_24313]
    ring

theorem dedekind_curve_prime_polynomial : dedekind_weierstrass_hypothesis_1 := by
  intro h_arg_14764 p _ K _ ψ J s V Z ν c hψ hp blo_104 h_loc_9291 hs hsne hsg h_ne_zero_681 hVc hν h_mem_813 int_109 hc
  classical
  have h_loc_11664 := ten_million_le_of_degree_bound hp
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero' (by omega)
  have trace_bound_of_entry_bounds : J.trace = 0 := blo_104.1
  have hD : J 0 0 ^ 2 + J 0 1 * J 1 0 ≠ 0 := by
    have dif_105 := blo_104.2.1
    have h_loc_1143 := trace_bound_of_entry_bounds
    rw [Matrix.det_fin_two] at dif_105
    rw [Matrix.trace_fin_two] at h_loc_1143
    intro h
    apply dif_105
    linear_combination J 0 0 * h_loc_1143 - h
  have h_loc_8622 : (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset.card ≤ 4 :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have h_iff_23 : ∀ κ : ZMod p, κ ^ 4 = 1 → κ ∈ (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset :=
    fun κ h => by rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num)]; exact h
  have h_loc_23460 : ((V ∪ (V ×ˢ V ×ˢ (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset).image
      fun w => w.2.1 - w.2.2 • w.1).filter (· ≠ 0)).card ≤ 36 + 36 * (36 * 4) := by
    refine (Finset.card_filter_le _ _).trans
      ((Finset.card_union_le _ _).trans (add_le_add hVc ?_))
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product]
    exact Nat.mul_le_mul hVc (Nat.mul_le_mul hVc h_loc_8622)
  obtain ⟨η, ζ, h_arg_14403, h_arg_11223, h_arg_3075, hgen⟩ := linear_independent_of_local_matrix ((V ∪ (V ×ˢ V ×ˢ
    (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset).image fun w => w.2.1 - w.2.2 • w.1).filter
      (· ≠ 0))
    (fun d hd => (Finset.mem_filter.1 hd).2) (by omega) h2
  have h_ne_zero_1147 : ∀ v ∈ V, v ≠ 0 := fun v wed_100 h0 => hν (by rw [← h_mem_813 v wed_100, h0, zero_dotProduct])
  have h_ne_zero_19 : ∀ v ∈ V, v ⬝ᵥ η ≠ 0 := fun v wed_100 =>
    hgen v (Finset.mem_filter.2 ⟨Finset.mem_union_left _ wed_100, h_ne_zero_1147 v wed_100⟩)
  have h_loc_18392 : ∀ v ∈ V, ∀ v' ∈ V, ∀ κ : ZMod p, κ ^ 4 = 1 → v' - κ • v ≠ 0 →
      (v' - κ • v) ⬝ᵥ η ≠ 0 := fun v wed_100 v' hv' κ hκ eva_108 =>
    hgen _ (Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image.2
      ⟨(v, v', κ), Finset.mem_product.2 ⟨wed_100, Finset.mem_product.2 ⟨hv', h_iff_23 κ hκ⟩⟩, rfl⟩), eva_108⟩)
  obtain ⟨B, -, h_le_5528⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := insert 0 (Z.image fun z => z ⬝ᵥ η)) (t := Finset.univ) (by
      rw [Finset.card_univ, ZMod.card]
      have := Finset.card_image_le (s := Z) (f := fun z => z ⬝ᵥ η)
      exact (Finset.card_insert_le _ _).trans_lt (by omega))
  have hB0 : B ≠ 0 := fun h => h_le_5528 (h ▸ Finset.mem_insert_self _ _)
  have h_mem_481 : ∀ z ∈ Z, z ⬝ᵥ η ≠ B := fun z hz h =>
    h_le_5528 (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨z, hz, h⟩))
  by_contra szp_100
  push Not at szp_100
  obtain ⟨α, hα⟩ : ∃ α : SL(2, ZMod p) × (Fin 3 → ZMod p) → ZMod p,
      ∀ q, α q = (2 * q.1 0 0 * B - 2 * (q.2 ⬝ᵥ η)) / q.1 1 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : SL(2, ZMod p) × (Fin 3 → ZMod p) → ZMod p × ZMod p,
      ∀ q, χ q = (-q.1 0 0 / q.1 1 0, -2 * (q.2 ⬝ᵥ crossProduct η ζ) / q.1 1 0) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : SL(2, ZMod p) × (Fin 3 → ZMod p) → K,
      ∀ q, C q = c q.1 q.2 * ψ (-2 * B * (q.2 ⬝ᵥ ζ) / q.1 1 0) := ⟨_, fun _ => rfl⟩
  have h_loc_20923 : ∀ σ t : ZMod p, ∑ q ∈ s ×ˢ V,
      (C q * ψ ((χ q).1 * t ^ 2 + (χ q).2 * t)) * ψ (α q * σ) = 0 := by
    intro σ t
    obtain ⟨hxx, h_le_3077⟩ := cross_product_dot_identities h_arg_14403 h_arg_11223 h_arg_3075 B σ t
    have h_loc_21712 : B • ζ + σ • η + t • crossProduct η ζ ∉ Z := fun h => h_mem_481 _ h h_le_3077
    refine Eq.trans ?_ (szp_100 _ h_loc_21712)
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun v _ => ?_
    have hcg := (hsg g hg).1
    have hx : (B • ζ + σ • η + t • crossProduct η ζ) ⬝ᵥ v =
        B * (v ⬝ᵥ ζ) + σ * (v ⬝ᵥ η) + t * (v ⬝ᵥ crossProduct η ζ) := by
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_comm ζ, dotProduct_comm η, dotProduct_comm (crossProduct η ζ)]
    have h_loc_9650 : (g 0 0 * (2 * B * σ - t ^ 2) - 2 * (B * (v ⬝ᵥ ζ) + σ * (v ⬝ᵥ η) +
        t * (v ⬝ᵥ crossProduct η ζ))) / g 1 0 = -2 * B * (v ⬝ᵥ ζ) / g 1 0 +
          (-g 0 0 / g 1 0 * t ^ 2 + -2 * (v ⬝ᵥ crossProduct η ζ) / g 1 0 * t) +
          (2 * g 0 0 * B - 2 * (v ⬝ᵥ η)) / g 1 0 * σ := by
      field_simp
      ring
    rw [hxx, hx, h_loc_9650]
    simp only [hC, hχ, hα, AddChar.map_add_eq_mul]
    ring
  obtain ⟨g₀, hg₀⟩ := hsne
  obtain ⟨v₀, hv₀⟩ := h_ne_zero_681
  have hq₀ : (g₀, v₀) ∈ s ×ˢ V := Finset.mem_product.2 ⟨hg₀, hv₀⟩
  have h_exists_106 : ∀ t : ZMod p, ∑ q ∈ (s ×ˢ V).filter fun q => α q = α (g₀, v₀),
      C q * ψ ((χ q).1 * t ^ 2 + (χ q).2 * t) = 0 := by
    intro t
    have hsplit : ∀ σ : ZMod p, ∑ f ∈ (s ×ˢ V).image α,
        (∑ q ∈ (s ×ˢ V).filter fun q => α q = f, C q * ψ ((χ q).1 * t ^ 2 + (χ q).2 * t)) *
          ψ (f * σ) = 0 := by
      intro σ
      refine Eq.trans ?_ ((Finset.sum_fiberwise_of_maps_to
        (fun q hq => Finset.mem_image_of_mem α hq) _).trans (h_loc_20923 σ t))
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [(Finset.mem_filter.1 hq).2]
    exact fourier_coeff_zero_of_sum_zero ψ hψ ((s ×ˢ V).image α)
      (fun f => ∑ q ∈ (s ×ˢ V).filter fun q => α q = f, C q * ψ ((χ q).1 * t ^ 2 + (χ q).2 * t))
      hsplit (α (g₀, v₀)) (Finset.mem_image_of_mem α hq₀)
  have h_loc_4166 : ((s ×ˢ V).filter fun q => α q = α (g₀, v₀)).card ≤ 144 := by
    have hsub : (s ×ˢ V).filter (fun q => α q = α (g₀, v₀)) ⊆ V.biUnion fun v =>
        (s.filter fun g => α (g, v) = α (g₀, v₀)).image fun g => (g, v) := by
      intro q hq
      obtain ⟨h_loc_17231, h_loc_18864⟩ := Finset.mem_filter.1 hq
      obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := Finset.mem_product.1 h_loc_17231
      exact Finset.mem_biUnion.2
        ⟨q.2, rat_norm_inv_two_le_one, Finset.mem_image.2 ⟨q.1, Finset.mem_filter.2 ⟨tangent_size_one_of_height_axioms, h_loc_18864⟩, rfl⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ v ∈ V, ((s.filter fun g => α (g, v) = α (g₀, v₀)).image fun g => (g, v)).card
        ≤ ∑ _v ∈ V, 4 := Finset.sum_le_sum fun v wed_100 => by
          refine Finset.card_image_le.trans ?_
          simp only [hα]
          exact nontriangular_fiber_bound trace_bound_of_entry_bounds hD h_loc_9291 h2 hs (fun g hg => (hsg g hg).1) hB0 (h_ne_zero_19 v wed_100) _
      _ = 4 * V.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 144 := by omega
  have bounded_field_representation_one : ((s ×ˢ V).filter fun q => α q = α (g₀, v₀)).filter (fun q => χ q = χ (g₀, v₀)) =
      {(g₀, v₀)} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h_loc_17231, h_loc_18864⟩, h_loc_20922⟩
      obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := Finset.mem_product.1 h_loc_17231
      simp only [hα, hχ, Prod.mk.injEq] at h_loc_18864 h_loc_20922
      obtain ⟨h1, h2'⟩ := fiber_bound_of_neg_disjoint trace_bound_of_entry_bounds h_loc_9291 h2 hs hsg hν h_mem_813 h_loc_18392 hg₀ tangent_size_one_of_height_axioms hv₀ rat_norm_inv_two_le_one
        h_loc_18864.symm h_loc_20922.1.symm
      exact Prod.ext h1.symm h2'.symm
    · rintro rfl
      exact ⟨⟨hq₀, rfl⟩, rfl⟩
  have hS : ∑ q ∈ ((s ×ˢ V).filter fun q => α q = α (g₀, v₀)).filter
      (fun q => χ q = χ (g₀, v₀)), C q = 0 :=
    h_arg_14764 p K ψ (((s ×ˢ V).filter fun q => α q = α (g₀, v₀)).image χ)
      (fun z => ∑ q ∈ ((s ×ˢ V).filter fun q => α q = α (g₀, v₀)).filter (fun q => χ q = z), C q)
      hψ (double_pow_lt_prime hp (Finset.card_image_le.trans h_loc_4166)) (fun t => by
        refine Eq.trans ?_ ((Finset.sum_fiberwise_of_maps_to
          (fun q hq => Finset.mem_image_of_mem χ hq) _).trans (h_exists_106 t))
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [(Finset.mem_filter.1 hq).2])
      (χ (g₀, v₀)) (Finset.mem_image_of_mem χ (Finset.mem_filter.2 ⟨hq₀, rfl⟩))
  rw [bounded_field_representation_one, Finset.sum_singleton, hC] at hS
  exact mul_ne_zero (hc g₀ hg₀ v₀ hv₀) (add_char_ne_zero ψ _) hS

end Corollaries_1
