module
public import P.PeriodMatrixFactor_M88359

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1

section Bounds
variable {F : Type} [Field F]

private lemma absolute_value_sum_mul_bound (w : AbsoluteValue F ℝ) (n : ℕ) (c u : ℕ → F) {ν : ℝ} (hν : 0 ≤ ν)
    (hc : ∀ j, w (c j) ≤ ν) (hu : ∀ j, j ≤ n → w (u j) ≤ 1) :
    w (∑ j ∈ Finset.range (n + 1), c j * u j) ≤ (n + 1) * ν ∧
      (IsNonarchimedean w → w (∑ j ∈ Finset.range (n + 1), c j * u j) ≤ ν) := by
  have h_loc_5629 : ∀ j ∈ Finset.range (n + 1), w (c j * u j) ≤ ν := fun j hj => by
    rw [map_mul]
    calc w (c j) * w (u j) ≤ ν * 1 :=
          mul_le_mul (hc j) (hu j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (w.nonneg _) hν
      _ = ν := mul_one ν
  refine ⟨?_, fun hw => ?_⟩
  · calc _ ≤ ∑ j ∈ Finset.range (n + 1), w (c j * u j) := w.sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (n + 1), ν := Finset.sum_le_sum h_loc_5629
      _ = (n + 1) * ν := by simp
  · obtain ⟨b, hb, hle⟩ :=
      hw.finset_image_add_of_nonempty (fun j => c j * u j) (s := Finset.range (n + 1)) ⟨0, by simp⟩
    exact hle.trans (h_loc_5629 b hb)

private lemma abs_eval_le_of_abs_le_one (w : AbsoluteValue F ℝ) (p : F[X]) {ν : ℝ} (hν : 0 ≤ ν)
    (hp : ∀ j, w (p.coeff j) ≤ ν) {x : F} (hx : w x ≤ 1) :
    w (p.eval x) ≤ (p.natDegree + 1) * ν ∧ (IsNonarchimedean w → w (p.eval x) ≤ ν) := by
  rw [eval_eq_sum_range]
  exact absolute_value_sum_mul_bound w _ _ _ hν hp fun j _ => by rw [map_pow]; exact pow_le_one₀ (w.nonneg x) hx

private lemma abs_scaled_eval_le (w : AbsoluteValue F ℝ) (p : F[X]) {ν : ℝ} (hν : 0 ≤ ν)
    (hp : ∀ j, w (p.coeff j) ≤ ν) {x s : F} (hxs : x * s = 1) (hs : w s ≤ 1) {D : ℕ}
    (hD : p.natDegree ≤ D) :
    w (p.eval x * s ^ D) ≤ (p.natDegree + 1) * ν ∧
      (IsNonarchimedean w → w (p.eval x * s ^ D) ≤ ν) := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  simp_rw [mul_assoc]
  refine absolute_value_sum_mul_bound w _ _ (fun j => x ^ j * s ^ D) hν hp fun j hj => ?_
  have h_le_1623 : j ≤ D := hj.trans hD
  have e : x ^ j * s ^ D = s ^ (D - j) := by
    calc x ^ j * s ^ D = x ^ j * (s ^ j * s ^ (D - j)) := by rw [← pow_add, Nat.add_sub_cancel' h_le_1623]
      _ = (x * s) ^ j * s ^ (D - j) := by rw [mul_pow]; ring
      _ = s ^ (D - j) := by rw [hxs, one_pow, one_mul]
  simp only [e, map_pow]
  exact pow_le_one₀ (w.nonneg s) hs

private lemma abs_basis_le_of_structure_constants {ι : Type} [Fintype ι] (w : AbsoluteValue F ℝ) (z : ι → F) (i₀ : ι)
    (hz : z i₀ ≠ 0) (E : ι → ι → ι → F) (hE : ∀ l l', z l * z l' = ∑ a, E l l' a * z a) {β : ℝ}
    (hβ : ∀ l l' a, w (E l l' a) ≤ β) (l : ι) :
    w (z l) ≤ Fintype.card ι * β ∧ (IsNonarchimedean w → w (z l) ≤ β) := by
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_max_image Finset.univ (fun a => w (z a)) ⟨i₀, Finset.mem_univ _⟩
  have hM : 0 < w (z b) := (w.pos hz).trans_le (hb i₀ (Finset.mem_univ _))
  have h_ne_zero_1056 : 0 ≤ β := (w.nonneg _).trans (hβ i₀ i₀ i₀)
  have h_loc_5629 : ∀ a, w (E l b a * z a) ≤ β * w (z b) := fun a => by
    rw [map_mul]
    exact mul_le_mul (hβ l b a) (hb a (Finset.mem_univ _)) (w.nonneg _) h_ne_zero_1056
  have key : w (z l) * w (z b) = w (∑ a, E l b a * z a) := by rw [← map_mul, hE]
  refine ⟨?_, fun hw => ?_⟩
  · refine le_of_mul_le_mul_right ?_ hM
    rw [key]
    calc _ ≤ ∑ a, w (E l b a * z a) := w.sum_le _ _
      _ ≤ ∑ _a : ι, β * w (z b) := Finset.sum_le_sum fun a _ => h_loc_5629 a
      _ = Fintype.card ι * β * w (z b) := by simp [mul_assoc]
  · obtain ⟨a, -, ha⟩ := hw.finset_image_add_of_nonempty (fun a => E l b a * z a)
      (s := Finset.univ) ⟨i₀, Finset.mem_univ _⟩
    refine le_of_mul_le_mul_right ?_ hM
    rw [key]
    exact ha.trans (h_loc_5629 a)

private lemma basis_bound_of_mul_expansion (w : AbsoluteValue F ℝ) {m g N : ℕ} {ν : ℝ} (hν : 1 ≤ ν)
    (hm : m + 1 ≤ g) (hN : g * (2 * g + 1) ≤ N) (z : Fin (m + 1) → F) (hz : z 0 = 1)
    (E : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F)
    (hE : ∀ l l', z l * z l' = ∑ a, E l l' a * z a)
    (hB : ∀ l l' a, w (E l l' a) ≤ (2 * g + 1) * ν)
    (hB' : IsNonarchimedean w → ∀ l l' a, w (E l l' a) ≤ ν) (l : Fin (m + 1)) :
    abs_value_bound w N (z l) (ν ^ N) := by
  have h_loc_8439 : z 0 ≠ 0 := by rw [hz]; exact one_ne_zero
  have hN1 : N ≠ 0 := by nlinarith
  have h_lt_461 : ν ≤ ν ^ N := le_self_pow₀ hν hN1
  refine ⟨?_, fun hw => ((abs_basis_le_of_structure_constants w z 0 h_loc_8439 E hE (hB' hw) l).2 hw).trans h_lt_461⟩
  have h1 := (abs_basis_le_of_structure_constants w z 0 h_loc_8439 E hE hB l).1
  have hm' : ((m + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hm
  have hN' : ((g * (2 * g + 1) : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
  push_cast at hm' hN'
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h1
  have h_loc_5653 : 0 ≤ ν := zero_le_one.trans hν
  calc w (z l) ≤ (m + 1) * ((2 * g + 1) * ν) := h1
    _ ≤ g * ((2 * g + 1) * ν) := by gcongr
    _ = (g * (2 * g + 1)) * ν := by ring
    _ ≤ N * ν := by gcongr
    _ ≤ N * ν ^ N := by gcongr

end Bounds

section Values
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : poi_100 F K}
  {φ : O.1 →+* F}

private lemma value_mul_2 (hφ : ∀ f : O.1, φ f = value_1 O f) {f g : K} (hf : f ∈ O.1)
    (hg : g ∈ O.1) : value_1 O (f * g) = value_1 O f * value_1 O g := by
  have h := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at h
  exact h

private lemma value_add_of_mem (hφ : ∀ f : O.1, φ f = value_1 O f) {f g : K} (hf : f ∈ O.1)
    (hg : g ∈ O.1) : value_1 O (f + g) = value_1 O f + value_1 O g := by
  have h := map_add φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at h
  exact h

private lemma sum_mem_and_value_eq (hφ : ∀ f : O.1, φ f = value_1 O f)
    (hc : ∀ c : F, value_1 O (algebraMap F K c) = c)
    {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ value_1 O (∑ i ∈ s, f i) = ∑ i ∈ s, value_1 O (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨zero_mem _, by simpa using hc 0⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [value_add_of_mem hφ (hf a) ih.1, ih.2]⟩

private lemma value_aeval (hφ : ∀ f : O.1, φ f = value_1 O f)
    (hc : ∀ c : F, value_1 O (algebraMap F K c) = c) {t : K} (ht : t ∈ O.1) (p : F[X]) :
    aeval t p ∈ O.1 ∧ value_1 O (aeval t p) = p.eval (value_1 O t) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using ⟨O.2.1 a, hc a⟩
  | add p q hp hq =>
    rw [map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [value_add_of_mem hφ hp.1 hq.1, hp.2, hq.2, eval_add]⟩
  | monomial n a h =>
    have e : aeval t (C a * X ^ (n + 1)) = aeval t (C a * X ^ n) * t := by
      simp [pow_succ, mul_assoc]
    rw [e]
    refine ⟨mul_mem h.1 ht, ?_⟩
    rw [value_mul_2 hφ h.1 ht, h.2]
    simp [pow_succ, mul_assoc]

end Values

theorem absolute_value_estimate_2 : triple_iterate_uniform_bound_of_integrality := by
  intro _ hV G hG F K _ _ _ _ 𝓑 P y g H hS O w ν hν hw ht hω
  obtain ⟨φ, hφ, hc, hinv⟩ := (hV F K).1 O
  have h_loc_5653 : 0 ≤ ν := zero_le_one.trans hν
  have hcard : 𝓑.m + 1 ≤ g := by
    have h1 := hS.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    exact h1 ▸ hS.degree.1
  have hN : g * (2 * g + 1) ≤ G^[3] g := by
    have h_loc_1919 : ∀ b, b ≤ G b := fun b =>
      ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)
    have h2 : g ≤ G^[2] g := (h_loc_1919 g).trans (h_loc_1919 (G g))
    have h3 : G g ≤ G^[3] g := by
      rw [Function.iterate_succ_apply']
      exact hG.1 h2
    have h4 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : g * (2 * g + 1) ≤ (g + 2) ^ 3 := by
      have e : (g + 2) ^ 3 = g ^ 3 + 6 * g ^ 2 + 12 * g + 8 := by ring
      rw [e]
      nlinarith [Nat.zero_le (g ^ 3)]
    exact h5.trans (h4.trans ((hG.2 g).trans h3))
  have exists_weighted_homogeneous_monic_relation : ∀ l l' a, (𝓑.table l l' a).natDegree ≤ 2 * g := fun l l' a => by
    by_cases h0 : 𝓑.table l l' a = 0
    · simp [h0]
    · have := 𝓑.transition_compatibility l l' a h0
      have := hS.degree_le_card_standard_monomials l
      have := hS.degree_le_card_standard_monomials l'
      omega
  have bounded_field_representation_one : value_1 O 1 = 1 := by simpa using hc 1
  set τ := value_1 O 𝓑.t with hτ
  have hrel : ∀ l l', value_1 O (𝓑.ω l) * value_1 O (𝓑.ω l') =
      ∑ a, (𝓑.table l l' a).eval τ * value_1 O (𝓑.ω a) := fun l l' => by
    have hmem : ∀ a, aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a ∈ O.1 := fun a =>
      mul_mem (value_aeval hφ hc ht _).1 (hω a)
    rw [← value_mul_2 hφ (hω l) (hω l'), 𝓑.mul_eq, (sum_mem_and_value_eq hφ hc _ _ hmem).2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [value_mul_2 hφ (value_aeval hφ hc ht _).1 (hω a), (value_aeval hφ hc ht _).2]
  have hx0 : value_1 O (𝓑.ω 0) = 1 := by rw [𝓑.pow_zero_eq, bounded_field_representation_one]
  refine ⟨fun hτ1 l => ?_, fun hτ1 l => ?_⟩
  · refine basis_bound_of_mul_expansion w hν hcard hN (fun l => value_1 O (𝓑.ω l)) hx0
      (fun l l' a => (𝓑.table l l' a).eval τ) hrel (fun l l' a => ?_) (fun hw' l l' a => ?_) l
    · have h := (abs_eval_le_of_abs_le_one w (𝓑.table l l' a) h_loc_5653 (hw l l' a) hτ1).1
      refine h.trans ?_
      have : ((𝓑.table l l' a).natDegree : ℝ) ≤ 2 * g := by exact_mod_cast exists_weighted_homogeneous_monic_relation l l' a
      gcongr
    · exact (abs_eval_le_of_abs_le_one w (𝓑.table l l' a) h_loc_5653 (hw l l' a) hτ1).2 hw'
  ·
    have h_le_4907 : τ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hτ1
      exact absurd hτ1 (by norm_num)
    have exc_101 : 𝓑.t ≠ 0 := by
      intro h0
      apply h_le_4907
      rw [hτ, h0]
      simpa using hc 0
    have hti : 𝓑.t⁻¹ ∈ O.1 := hinv 𝓑.t h_le_4907
    set σ := value_1 O 𝓑.t⁻¹ with hσ
    have h_loc_21455 : τ * σ = 1 := by
      rw [hτ, hσ, ← value_mul_2 hφ ht hti, mul_inv_cancel₀ exc_101, bounded_field_representation_one]
    have hσ1 : w σ ≤ 1 := by
      have h := congrArg w h_loc_21455
      rw [map_mul, map_one] at h
      nlinarith [w.nonneg σ]
    have ten_101 : ∀ n, 𝓑.t⁻¹ ^ n ∈ O.1 ∧ value_1 O (𝓑.t⁻¹ ^ n) = σ ^ n := fun n => by
      simpa using value_aeval hφ hc hti (X ^ n)
    have hy : ∀ l, value_1 O (𝓑.ω l / 𝓑.t ^ 𝓑.d l) = value_1 O (𝓑.ω l) * σ ^ 𝓑.d l := fun l => by
      rw [div_eq_mul_inv, ← inv_pow, value_mul_2 hφ (hω l) (ten_101 _).1, (ten_101 _).2]
    have hy0 : value_1 O (𝓑.ω 0 / 𝓑.t ^ 𝓑.d 0) = 1 := by
      rw [hy, hx0, 𝓑.d_zero, pow_zero, one_mul]
    have hbound : ∀ l l' a e, e = (𝓑.table l l' a).eval τ * σ ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) →
        w e ≤ (2 * g + 1) * ν ∧ (IsNonarchimedean w → w e ≤ ν) := by
      rintro l l' a e rfl
      by_cases h0 : 𝓑.table l l' a = 0
      · rw [h0, eval_zero, zero_mul, map_zero]
        exact ⟨mul_nonneg (by positivity) h_loc_5653, fun _ => h_loc_5653⟩
      have hD : (𝓑.table l l' a).natDegree ≤ 𝓑.d l + 𝓑.d l' - 𝓑.d a := by
        have := 𝓑.transition_compatibility l l' a h0
        omega
      obtain ⟨h1, h2⟩ := abs_scaled_eval_le w (𝓑.table l l' a) h_loc_5653 (hw l l' a) h_loc_21455 hσ1 hD
      refine ⟨h1.trans ?_, h2⟩
      have : ((𝓑.table l l' a).natDegree : ℝ) ≤ 2 * g := by exact_mod_cast exists_weighted_homogeneous_monic_relation l l' a
      gcongr
    refine basis_bound_of_mul_expansion w hν hcard hN (fun l => value_1 O (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) hy0
      (fun l l' a => (𝓑.table l l' a).eval τ * σ ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a))
      (fun l l' => ?_) (fun l l' a => (hbound l l' a _ rfl).1)
      (fun hw' l l' a => (hbound l l' a _ rfl).2 hw') l
    simp only [hy]
    calc value_1 O (𝓑.ω l) * σ ^ 𝓑.d l * (value_1 O (𝓑.ω l') * σ ^ 𝓑.d l')
        = (value_1 O (𝓑.ω l) * value_1 O (𝓑.ω l')) * σ ^ (𝓑.d l + 𝓑.d l') := by ring
      _ = _ := by
        rw [hrel, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h0 : 𝓑.table l l' a = 0
        · rw [h0, eval_zero, zero_mul, zero_mul, zero_mul, zero_mul]
        · have hle := 𝓑.transition_compatibility l l' a h0
          conv_lhs => rw [← Nat.sub_add_cancel (show 𝓑.d a ≤ 𝓑.d l + 𝓑.d l' by omega), pow_add]
          ring

end Corollaries_1.Curves_1
