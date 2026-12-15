module
public import P.OppositeEigenvectorCriterion_M96577

@[expose] public section

namespace Corollaries_1

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace weierstrass_dedekind_criterion

open ValuationIntegralityCriterion PolynomialPrimes

namespace fueter_polya_assertion

variable {p : ℕ} [Fact p.Prime]


noncomputable def residue_character_sum_1 (κ : (Fin 3 → ℤ) → ℤ) (c : Fin 3 → ZMod 48) : ℂ := (κ fun i => ((c i).val : ℤ) : ℂ)

theorem torsion_value_product_expansion {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p)) (τ : ℍ) :
    star (period_coordinate_value κ τ) ⬝ᵥ tensor_action_1 ρ g (period_coordinate_value κ τ) =
      ∑ c, ∑ c', residue_character_sum_1 κ c * residue_character_sum_1 κ c' *
        ∏ i, star (fun x : ZMod p => modular_residue_value (c' i) τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => modular_residue_value (c i) τ x) := by
  have hθ : period_coordinate_value κ τ = fun x : Fin 3 → ZMod p =>
      ∑ c, residue_character_sum_1 κ c * ∏ i, modular_residue_value (c i) τ (x i) := funext (residue_value_product_expansion hκ τ)
  have hW : tensor_action_1 ρ g (period_coordinate_value κ τ) = fun x => ∑ c, residue_character_sum_1 κ c *
      ∏ i, (ρ g *ᵥ fun x : ZMod p => modular_residue_value (c i) τ x) (x i) := by
    funext x
    rw [hθ]
    calc _ = ∑ c, residue_character_sum_1 κ c * tensor_action_1 ρ g (fun y => ∏ i, (fun x : ZMod p => modular_residue_value (c i) τ x) (y i)) x := by
          simp only [tensor_action_1, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by simp only [tensor_action_pure_tensor]
  have hs : ∀ c, star (residue_character_sum_1 κ c) = residue_character_sum_1 κ c := fun c => by simp [residue_character_sum_1]
  rw [hW, hθ]
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', hs, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  have := inner_product_pure_tensors (fun i => ρ g *ᵥ fun x : ZMod p => modular_residue_value (c i) τ x)
    (fun i => fun x : ZMod p => modular_residue_value (c' i) τ x)
  simp only [dotProduct, Pi.star_apply] at this
  rw [← this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_prod]
  ring

theorem weighted_residue_error_bound (w : (Fin 3 → ZMod 48) → ℝ) (hw : ∀ c, 0 ≤ w c) (exists_norm_reduction : ∀ c, w c ^ 2 = w c)
    (m : ZMod 48 → ℝ) (E : (Fin 3 → ZMod 48) → (Fin 3 → ZMod 48) → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hE : ∀ c c', w c ≠ 0 → w c' ≠ 0 → E c c' ≤ δ * ((∏ i, m (c i)) * ∏ i, m (c' i))) :
    ∑ c, ∑ c', w c * w c' * E c c' ≤ δ * 48 ^ 3 * ∑ c, w c * ∏ i, m (c i) ^ 2 := by
  set X : (Fin 3 → ZMod 48) → ℝ := fun c => ∏ i, m (c i) with hX
  have h1 : ∑ c, ∑ c', w c * w c' * E c c' ≤ δ * (∑ c, w c * X c) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c' _ => ?_
    by_cases hc : w c = 0
    · simp [hc]
    by_cases hc' : w c' = 0
    · simp [hc']
    calc w c * w c' * E c c' ≤ w c * w c' * (δ * (X c * X c')) :=
          mul_le_mul_of_nonneg_left (hE c c' hc hc') (mul_nonneg (hw c) (hw c'))
      _ = δ * (w c * X c * (w c' * X c')) := by ring
  have hle : ∀ c, w c ≤ 1 := fun c => by
    have h := exists_norm_reduction c
    have h0 := hw c
    nlinarith
  have h2 : (∑ c, w c * X c) ^ 2 ≤ 48 ^ 3 * ∑ c, w c * X c ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun c => w c * X c)
    have e1 : ∑ c, w c * (w c * X c) = ∑ c, w c * X c :=
      Finset.sum_congr rfl fun c _ => by rw [← mul_assoc, ← sq, exists_norm_reduction]
    have e2 : ∑ c, (w c * X c) ^ 2 = ∑ c, w c * X c ^ 2 :=
      Finset.sum_congr rfl fun c _ => by rw [mul_pow, exists_norm_reduction]
    have spe_100 : ∑ c, w c ^ 2 ≤ 48 ^ 3 := by
      calc ∑ c, w c ^ 2 = ∑ c, w c := Finset.sum_congr rfl fun c _ => exists_norm_reduction c
        _ ≤ ∑ _c : Fin 3 → ZMod 48, (1 : ℝ) := Finset.sum_le_sum fun c _ => hle c
        _ = 48 ^ 3 := by simp; norm_num
    rw [e1, e2] at hcs
    have h0 : 0 ≤ ∑ c, w c * X c ^ 2 := Finset.sum_nonneg fun c _ => mul_nonneg (hw c) (sq_nonneg _)
    nlinarith
  have finite_prime_condition_of_max_valuation_diff : ∀ c, X c ^ 2 = ∏ i, m (c i) ^ 2 := fun c => by rw [hX, Finset.prod_pow]
  calc ∑ c, ∑ c', w c * w c' * E c c' ≤ δ * (∑ c, w c * X c) ^ 2 := h1
    _ ≤ δ * (48 ^ 3 * ∑ c, w c * X c ^ 2) := mul_le_mul_of_nonneg_left h2 hδ
    _ = δ * 48 ^ 3 * ∑ c, w c * ∏ i, m (c i) ^ 2 := by simp only [finite_prime_condition_of_max_valuation_diff]; ring

theorem residue_character_sum_norm_identity {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ) (c : Fin 3 → ZMod 48) :
    ‖residue_character_sum_1 κ c‖ ^ 2 = ‖residue_character_sum_1 κ c‖ ∧ residue_character_sum_1 κ c * residue_character_sum_1 κ c = (‖residue_character_sum_1 κ c‖ : ℂ) := by
  have h := hκ.1 fun i => ((c i).val : ℤ)
  set k := κ fun i => ((c i).val : ℤ) with hk
  have hk' : k = 0 ∨ k = 1 ∨ k = -1 := by
    split_ifs at h
    · have : (k - 1) * (k + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · right; left; linarith
      · right; right; linarith
    · left; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
  simp only [residue_character_sum_1, ← hk]
  rcases hk' with h0 | h0 | h0 <;> simp [h0]

theorem residue_character_sum_at_zero {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ) (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) :
    residue_character_sum_1 κ 0 = 0 := by
  have h := hκ.1 0
  have hc : ¬ ((6 : ℤ) ∣ ∑ i, (0 : Fin 3 → ℤ) i ∧ (0 : Fin 3 → ℤ) ⬝ᵥ (0 : Fin 3 → ℤ) ≡ 2 * n [ZMOD 48]) := by
    rintro ⟨-, h2⟩
    simp only [zero_dotProduct] at h2
    rcases hn with rfl | rfl | rfl | rfl <;> revert h2 <;> decide
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' hc)] at h
  have h0 : κ 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
  have h1 : (fun _ : Fin 3 => (0 : ℤ)) = 0 := rfl
  simp only [residue_character_sum_1, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  rw [h1, h0]
  simp

theorem norm_dot_product_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ √(complex_family_size u) * √(complex_family_size v) := by
  calc ‖star u ⬝ᵥ v‖ ≤ ∑ x, ‖u x‖ * ‖v x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
        simp [Pi.star_apply]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem prod_le_of_one_factor {a b : Fin 3 → ℝ} {δ : ℝ} (i : Fin 3) (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j)
    (hi : a i ≤ δ * b i) : ∏ j, a j ≤ δ * ∏ j, b j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ b (Finset.mem_univ i)]
  have h1 : ∏ j ∈ Finset.univ.erase i, a j ≤ ∏ j ∈ Finset.univ.erase i, b j :=
    Finset.prod_le_prod₀ (fun j _ => ha j) fun j _ => hab j
  have h2 : 0 ≤ ∏ j ∈ Finset.univ.erase i, a j := Finset.prod_nonneg fun j _ => ha j
  calc a i * ∏ j ∈ Finset.univ.erase i, a j ≤ (δ * b i) * ∏ j ∈ Finset.univ.erase i, b j :=
        mul_le_mul hi h1 h2 ((ha i).trans hi)
    _ = _ := by ring

theorem tensor_action_trivial (g : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) :
    tensor_action_1 (1 : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) g φ = φ := by
  funext x
  have h : ∀ y : Fin 3 → ZMod p,
      (∏ i, (1 : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) g (x i) (y i)) = if x = y then 1 else 0 := by
    intro y
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hxy)]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp only [tensor_action_1, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem modular_exponential_bound {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ) (τ : ℍ) (hy : 1 ≤ τ.im) (hp : 10 ^ 4 ≤ p) :
    (1 - 48 ^ 3 * (Real.exp (-(π * τ.im * ((p : ℝ) ^ 2 / 2) / (48 * p))) * (40 * p) ^ 2 /
        (Real.exp (-(200 * π * τ.im / p)) / 4))) *
      ∑ c : Fin 3 → ZMod 48, ‖residue_character_sum_1 κ c‖ * ∏ i, complex_family_size (fun x : ZMod p => modular_residue_value (c i) τ x) ≤
    ∑ x, ‖period_coordinate_value (p := p) κ τ x‖ ^ 2 := by
  set t : ZMod 48 → ZMod p → ℂ := fun d x => modular_residue_value d τ x with ht
  set s : ZMod 48 → ℝ := fun d => complex_family_size (t d) with hs
  set M : ℝ := Real.exp (-(200 * π * τ.im / p)) / 4 with hM
  set δ : ℝ := Real.exp (-(π * τ.im * ((p : ℝ) ^ 2 / 2) / (48 * p))) * (40 * p) ^ 2 / M with hδ
  set θ := period_coordinate_value (p := p) κ τ with hθ
  set S : ℝ := ∑ c : Fin 3 → ZMod 48, ‖residue_character_sum_1 κ c‖ * ∏ i, s (c i) with hS
  have hs0 : ∀ d, 0 ≤ s d := fun d => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hMs : ∀ d, M ≤ s d := fun d => modular_residue_family_size_lower_bound d τ hy hp
  have first_period_eq : 0 < M := by positivity
  have prime_bound_le : 0 ≤ δ := by positivity
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set D : (Fin 3 → ZMod 48) → (Fin 3 → ZMod 48) → ℂ := fun c c' => ∏ i, star (t (c' i)) ⬝ᵥ t (c i) with hD
  have val_151 : ((∑ x, ‖θ x‖ ^ 2 : ℝ) : ℂ) = ∑ c, ∑ c', residue_character_sum_1 κ c * residue_character_sum_1 κ c' * D c c' := by
    have := torsion_value_product_expansion hκ (1 : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) 1 τ
    rw [tensor_action_trivial] at this
    simp only [map_one, one_mulVec] at this
    rw [← this]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_sum,
      Complex.ofReal_pow]
    rfl
  have hdiag : ∀ d, star (t d) ⬝ᵥ t d = (s d : ℂ) := fun d => by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', hs, complex_family_size, Complex.ofReal_sum,
      Complex.ofReal_pow]
  have hSc : ((S : ℝ) : ℂ) = ∑ c, ∑ c', residue_character_sum_1 κ c * residue_character_sum_1 κ c' * (if c = c' then D c c' else 0) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hS, hD, hdiag,
      (residue_character_sum_norm_identity hκ _).2, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]
  have hdiff : ‖((∑ x, ‖θ x‖ ^ 2 : ℝ) : ℂ) - (S : ℂ)‖ ≤ δ * 48 ^ 3 * ∑ c, ‖residue_character_sum_1 κ c‖ * ∏ i, √(s (c i)) ^ 2 := by
    rw [val_151, hSc, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun c _ => (by
      rw [← Finset.sum_sub_distrib]
      exact norm_sum_le _ _ : _ ≤ ∑ c', ‖residue_character_sum_1 κ c * residue_character_sum_1 κ c' * D c c' -
        residue_character_sum_1 κ c * residue_character_sum_1 κ c' * (if c = c' then D c c' else 0)‖)) ?_
    have heq : ∀ c c', ‖residue_character_sum_1 κ c * residue_character_sum_1 κ c' * D c c' -
        residue_character_sum_1 κ c * residue_character_sum_1 κ c' * (if c = c' then D c c' else 0)‖ =
        ‖residue_character_sum_1 κ c‖ * ‖residue_character_sum_1 κ c'‖ * (if c = c' then 0 else ‖D c c'‖) := by
      intro c c'
      split_ifs <;> simp
    simp only [heq]
    refine weighted_residue_error_bound (fun c => ‖residue_character_sum_1 κ c‖) (fun c => norm_nonneg _) (fun c => (residue_character_sum_norm_identity hκ c).1)
      (fun d => √(s d)) _ prime_bound_le ?_
    intro c c' _ _
    split_ifs with hcc
    · exact mul_nonneg prime_bound_le (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
        (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hcc
    simp only [hD, norm_prod, ← Finset.prod_mul_distrib]
    refine prod_le_of_one_factor i (fun j => norm_nonneg _) (fun j => ?_) ?_
    · exact (norm_dot_product_le _ _).trans (le_of_eq (mul_comm _ _))
    ·
      have h_loc_7251 := sum_residue_norms_le_exp τ 1 (c i) (c' i) ((p : ℝ) ^ 2 / 2) (by
        intro m m' hm hm' hmm
        have hmm' : (m : ZMod p) = m' := hmm.trans (one_mul _)
        have eva_108 : m ≠ m' := by rintro rfl; exact hi (hm.symm.trans hm')
        have hdvd : (p : ℤ) ∣ m - m' := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmm', sub_self]
        have hle : (p : ℤ) ≤ |m - m'| := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr eva_108)) ((dvd_abs _ _).mpr hdvd)
        have hle' : (p : ℝ) ≤ |(m : ℝ) - m'| := by exact_mod_cast hle
        have hsq : (p : ℝ) ^ 2 ≤ ((m : ℝ) - m') ^ 2 := by
          rw [← sq_abs ((m : ℝ) - m')]; exact pow_le_pow_left₀ hp0.le hle' 2
        nlinarith [sq_nonneg ((m : ℝ) + m')])
      have hG := modular_weight_bound (p := p) τ hy
      have hne_106 : 0 ≤ modular_height p τ := tsum_nonneg fun m => (Real.exp_pos _).le
      have hmm : M ≤ √(s (c i)) * √(s (c' i)) := by
        rw [← Real.sqrt_mul (hs0 _)]
        exact Real.le_sqrt_of_sq_le (by nlinarith [hMs (c i), hMs (c' i), first_period_eq])
      have h1 : ‖star (t (c' i)) ⬝ᵥ t (c i)‖ ≤ ∑ x : ZMod p, ‖modular_residue_value (c i) τ ((1 : ZMod p) * x)‖ * ‖modular_residue_value (c' i) τ x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
        simp [ht, Pi.star_apply, mul_comm]
      calc ‖star (t (c' i)) ⬝ᵥ t (c i)‖
          ≤ Real.exp (-(π * τ.im * ((p : ℝ) ^ 2 / 2) / (48 * p))) * modular_height p τ ^ 2 := h1.trans h_loc_7251
        _ ≤ Real.exp (-(π * τ.im * ((p : ℝ) ^ 2 / 2) / (48 * p))) * (40 * p) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hne_106 hG 2) (Real.exp_pos _).le
        _ = δ * M := by rw [hδ]; field_simp
        _ ≤ δ * (√(s (c i)) * √(s (c' i))) := mul_le_mul_of_nonneg_left hmm prime_bound_le
  have hsq : ∀ c : Fin 3 → ZMod 48, ∏ i, √(s (c i)) ^ 2 = ∏ i, s (c i) := fun c =>
    Finset.prod_congr rfl fun i _ => Real.sq_sqrt (hs0 _)
  simp only [hsq] at hdiff
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hdiff
  have := (abs_le.mp hdiff).1
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun c _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => hs0 _)
  nlinarith
private theorem norm_pairing_upper_triangular_le {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : representation_condition ρ)
    {g : SL(2, ZMod p)} (hlo_156 : g 1 0 = 0) (φ φ' : ZMod p → ℂ) :
    ‖star φ' ⬝ᵥ (ρ g *ᵥ φ)‖ ≤ ∑ x, ‖φ (g 0 0 * x)‖ * ‖φ' x‖ := by
  unfold dotProduct
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul, Pi.star_apply, norm_star, norm_action_upper_triangular hρ hlo_156, mul_comm]

private theorem sum_norm_mul_le {a : ZMod p} (ha : a ≠ 0) (φ φ' : ZMod p → ℂ) :
    ∑ x, ‖φ (a * x)‖ * ‖φ' x‖ ≤ √(complex_family_size φ) * √(complex_family_size φ') := by
  have h1 : ∑ x, ‖φ (a * x)‖ ^ 2 = complex_family_size φ := by
    unfold complex_family_size
    exact Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun x => rfl
  rw [← h1]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private theorem prime_le_sum_of_squares {a : ZMod p} (ha : a ^ 2 = -1) {d d' : ZMod 48} (hd : d ≠ 0) (m m' : ℤ)
    (hm : (m : ZMod 48) = d) (h_arg_10785 : (m' : ZMod 48) = d') (hmm : (m : ZMod p) = a * m') :
    (p : ℝ) ≤ (m : ℝ) ^ 2 + (m' : ℝ) ^ 2 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero] at hm
    exact hd hm.symm
  have hdvd : (p : ℤ) ∣ m ^ 2 + m' ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hmm, mul_pow, ha]
    ring
  have hpos : 0 < m ^ 2 + m' ^ 2 := by
    have := pow_pos (abs_pos.mpr hm0) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg m']
  have := Int.le_of_dvd hpos hdvd
  exact_mod_cast this

private theorem prod_three_le_of_one_factor {f g : Fin 3 → ℝ} (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) {δ : ℝ} (i0 : Fin 3)
    (h0 : f i0 ≤ δ * g i0) : ∏ i, f i ≤ δ * ∏ i, g i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i0),
    ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i0)]
  calc f i0 * ∏ i ∈ Finset.univ.erase i0, f i ≤ (δ * g i0) * ∏ i ∈ Finset.univ.erase i0, g i :=
        mul_le_mul h0 (Finset.prod_le_prod₀ (fun i _ => hf i) fun i _ => hfg i)
          (Finset.prod_nonneg fun i _ => hf i) ((hf i0).trans h0)
    _ = δ * (g i0 * ∏ i ∈ Finset.univ.erase i0, g i) := by ring

theorem symplectic_period_estimate {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ) (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : representation_condition ρ) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (blo_104 : zmod_two_by_two_matrix_condition J) (τ : ℍ) (hy : 1 ≤ τ.im) (hp : 10 ^ 4 ≤ p) {g : SL(2, ZMod p)} (hg : g ∈ special_linear_fiber J)
    (hlo_156 : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    ‖star (period_coordinate_value κ τ) ⬝ᵥ tensor_action_1 ρ g (period_coordinate_value κ τ)‖ ≤
      48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 / (Real.exp (-(200 * π * τ.im / p)) / 4)) *
        ∑ c : Fin 3 → ZMod 48, ‖residue_character_sum_1 κ c‖ * ∏ i, complex_family_size (fun x : ZMod p => modular_residue_value (c i) τ x) := by
  have ha := diagonal_entry_sq_eq_neg_one blo_104 hg hlo_156 h1 h2
  have ha0 : g 0 0 ≠ 0 := by
    intro h
    rw [h] at ha
    have h' : (1 : ZMod p) = 0 := by linear_combination ha
    exact one_ne_zero h'
  set M := Real.exp (-(200 * π * τ.im / p)) / 4 with hM
  have h_lt_1269 : 0 < M := by positivity
  have hs : ∀ d : ZMod 48, M ≤ complex_family_size (fun x : ZMod p => modular_residue_value d τ x) :=
    fun d => modular_residue_family_size_lower_bound d τ hy hp
  set δ := Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 / M with hδ
  have prime_bound_le : 0 ≤ δ := by positivity
  have hG := modular_weight_bound (p := p) τ hy
  have hne_106 : 0 ≤ modular_height p τ := tsum_nonneg fun m => (Real.exp_pos _).le
  have h_loc_16669 : ∀ d d' : ZMod 48,
      ‖star (fun x : ZMod p => modular_residue_value d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => modular_residue_value d τ x)‖ ≤
        √(complex_family_size (fun x : ZMod p => modular_residue_value d τ x)) * √(complex_family_size (fun x : ZMod p => modular_residue_value d' τ x)) :=
    fun d d' => (norm_pairing_upper_triangular_le hρ hlo_156 _ _).trans (sum_norm_mul_le ha0 _ _)
  have h_mem_526 : ∀ d d' : ZMod 48, d ≠ 0 →
      ‖star (fun x : ZMod p => modular_residue_value d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => modular_residue_value d τ x)‖ ≤
        δ * (√(complex_family_size (fun x : ZMod p => modular_residue_value d τ x)) *
          √(complex_family_size (fun x : ZMod p => modular_residue_value d' τ x))) := by
    intro d d' hd
    refine (norm_pairing_upper_triangular_le hρ hlo_156 _ _).trans ?_
    have h_loc_7251 := sum_residue_norms_le_exp τ (g 0 0) d d' (p : ℝ) (prime_le_sum_of_squares ha hd)
    have h_le_5587 : M ≤ √(complex_family_size (fun x : ZMod p => modular_residue_value d τ x)) *
        √(complex_family_size (fun x : ZMod p => modular_residue_value d' τ x)) := by
      rw [← Real.sqrt_mul (h_lt_1269.le.trans (hs d))]
      calc M = √(M * M) := (Real.sqrt_mul_self h_lt_1269.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul (hs d) (hs d') h_lt_1269.le (h_lt_1269.le.trans (hs d)))
    calc _ ≤ Real.exp (-(π * τ.im * p / (48 * p))) * modular_height p τ ^ 2 := h_loc_7251
      _ ≤ Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 := by gcongr
      _ = δ * M := by rw [hδ]; field_simp
      _ ≤ _ := by gcongr
  have hsq : ∀ d : ZMod 48, √(complex_family_size (fun x : ZMod p => modular_residue_value d τ x)) ^ 2 =
      complex_family_size (fun x : ZMod p => modular_residue_value d τ x) :=
    fun d => Real.sq_sqrt (Finset.sum_nonneg fun x _ => by positivity)
  rw [torsion_value_product_expansion hκ ρ g τ]
  calc _ ≤ ∑ c : Fin 3 → ZMod 48, ∑ c' : Fin 3 → ZMod 48, ‖residue_character_sum_1 κ c‖ * ‖residue_character_sum_1 κ c'‖ *
        ∏ i, ‖star (fun x : ZMod p => modular_residue_value (c' i) τ x) ⬝ᵥ
          (ρ g *ᵥ fun x : ZMod p => modular_residue_value (c i) τ x)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun c' _ => ?_))
        rw [norm_mul, norm_mul, norm_prod]
    _ ≤ δ * 48 ^ 3 * ∑ c : Fin 3 → ZMod 48, ‖residue_character_sum_1 κ c‖ *
        ∏ i, √(complex_family_size (fun x : ZMod p => modular_residue_value (c i) τ x)) ^ 2 := by
      refine weighted_residue_error_bound _ (fun c => norm_nonneg _) (fun c => (residue_character_sum_norm_identity hκ c).1)
        (fun d => √(complex_family_size (fun x : ZMod p => modular_residue_value d τ x))) _ prime_bound_le ?_
      intro c c' hc _
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact hc (by rw [residue_character_sum_at_zero hκ hn, norm_zero])
      obtain ⟨i0, mul_vec_mem_kernel⟩ : ∃ i, c i ≠ 0 := by
        by_contra h
        exact hc0 (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
      rw [← Finset.prod_mul_distrib]
      exact prod_three_le_of_one_factor (fun i => norm_nonneg _) (fun i => h_loc_16669 _ _) i0 (h_mem_526 _ _ mul_vec_mem_kernel)
    _ = _ := by
      simp only [hsq]
      ring


noncomputable def representation_weight (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (τ : ℍ) (g : SL(2, ZMod p)) : ℝ :=
  √(∑ d : ZMod 48, ∑ d' : ZMod 48,
    ‖star (fun x : ZMod p => modular_residue_value d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => modular_residue_value d τ x)‖ ^ 2 /
      (complex_family_size (fun x : ZMod p => modular_residue_value d τ x) * complex_family_size (fun x : ZMod p => modular_residue_value d' τ x)))

private theorem complex_family_size_nonneg {ι : Type*} [Fintype ι] (φ : ι → ℂ) : 0 ≤ complex_family_size φ :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem modular_pairing_sq_estimate (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (τ : ℍ) (g : SL(2, ZMod p)) :
    representation_weight ρ τ g ^ 2 = ∑ d : ZMod 48, ∑ d' : ZMod 48,
      ‖star (fun x : ZMod p => modular_residue_value d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => modular_residue_value d τ x)‖ ^ 2 /
        (complex_family_size (fun x : ZMod p => modular_residue_value d τ x) * complex_family_size (fun x : ZMod p => modular_residue_value d' τ x)) := by
  rw [representation_weight, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (by positivity) (mul_nonneg (complex_family_size_nonneg _) (complex_family_size_nonneg _))

private theorem modular_pairing_sq_le (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (τ : ℍ) (g : SL(2, ZMod p))
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ d d' : ZMod 48,
      ‖star (fun x : ZMod p => modular_residue_value d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => modular_residue_value d τ x)‖ ^ 2 ≤
        b * (complex_family_size (fun x : ZMod p => modular_residue_value d τ x) * complex_family_size (fun x : ZMod p => modular_residue_value d' τ x))) :
    representation_weight ρ τ g ^ 2 ≤ 48 ^ 2 * b := by
  rw [modular_pairing_sq_estimate]
  calc _ ≤ ∑ _d : ZMod 48, ∑ h_arg_11515 : ZMod 48, b :=
        Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun d' _ =>
          div_le_of_le_mul₀ (mul_nonneg (complex_family_size_nonneg _) (complex_family_size_nonneg _)) hb (h d d')
    _ = 48 ^ 2 * b := by simp [Finset.sum_const, ZMod.card]; ring

private theorem modular_residue_inner_bound (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (τ : ℍ) (g : SL(2, ZMod p))
    (d d' : ZMod 48) (hd : 0 < complex_family_size (fun x : ZMod p => modular_residue_value d τ x))
    (hd' : 0 < complex_family_size (fun x : ZMod p => modular_residue_value d' τ x)) :
    ‖star (fun x : ZMod p => modular_residue_value d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => modular_residue_value d τ x)‖ ≤
      representation_weight ρ τ g * (√(complex_family_size (fun x : ZMod p => modular_residue_value d τ x)) *
        √(complex_family_size (fun x : ZMod p => modular_residue_value d' τ x))) := by
  set F : ZMod 48 → ZMod 48 → ℝ := fun a b =>
    ‖star (fun x : ZMod p => modular_residue_value b τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => modular_residue_value a τ x)‖ ^ 2 /
      (complex_family_size (fun x : ZMod p => modular_residue_value a τ x) * complex_family_size (fun x : ZMod p => modular_residue_value b τ x)) with hF
  have hF0 : ∀ a b, 0 ≤ F a b := fun a b =>
    div_nonneg (by positivity) (mul_nonneg (complex_family_size_nonneg _) (complex_family_size_nonneg _))
  have h_loc_5629 : F d d' ≤ representation_weight ρ τ g ^ 2 := by
    rw [modular_pairing_sq_estimate]
    calc F d d' ≤ ∑ b, F d b := Finset.single_le_sum (fun b _ => hF0 d b) (Finset.mem_univ d')
      _ ≤ ∑ a, ∑ b, F a b :=
        Finset.single_le_sum (f := fun a => ∑ b, F a b) (fun a _ => Finset.sum_nonneg fun b _ => hF0 a b)
          (Finset.mem_univ d)
  rw [hF] at h_loc_5629
  simp only at h_loc_5629
  rw [div_le_iff₀ (mul_pos hd hd')] at h_loc_5629
  have hε : 0 ≤ representation_weight ρ τ g := Real.sqrt_nonneg _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hd'.le]
  exact h_loc_5629

theorem period_tensor_inner_bound {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (τ : ℍ) (hy : 1 ≤ τ.im) (hp : 10 ^ 4 ≤ p) (g : SL(2, ZMod p)) :
    ‖star (period_coordinate_value κ τ) ⬝ᵥ tensor_action_1 ρ g (period_coordinate_value κ τ)‖ ≤
      representation_weight ρ τ g ^ 3 * 48 ^ 3 *
        ∑ c : Fin 3 → ZMod 48, ‖residue_character_sum_1 κ c‖ * ∏ i, complex_family_size (fun x : ZMod p => modular_residue_value (c i) τ x) := by
  have hpos : ∀ d : ZMod 48, 0 < complex_family_size (fun x : ZMod p => modular_residue_value d τ x) := fun d =>
    lt_of_lt_of_le (by positivity) (modular_residue_family_size_lower_bound d τ hy hp)
  have hε : 0 ≤ representation_weight ρ τ g := Real.sqrt_nonneg _
  rw [torsion_value_product_expansion hκ ρ g τ]
  set E : ZMod 48 → ZMod 48 → ℂ := fun a b =>
    star (fun x : ZMod p => modular_residue_value b τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => modular_residue_value a τ x) with hE
  set m : ZMod 48 → ℝ := fun d => √(complex_family_size (fun x : ZMod p => modular_residue_value d τ x)) with hm
  have key := weighted_residue_error_bound (fun c => ‖residue_character_sum_1 κ c‖) (fun c => norm_nonneg _)
    (fun c => (residue_character_sum_norm_identity hκ c).1) m
    (fun c c' => ∏ i, ‖E (c i) (c' i)‖) (pow_nonneg hε 3) (by
      intro c c' _ _
      calc ∏ i, ‖E (c i) (c' i)‖ ≤ ∏ i, (representation_weight ρ τ g * (m (c i) * m (c' i))) :=
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
              (fun i _ => modular_residue_inner_bound ρ τ g (c i) (c' i) (hpos _) (hpos _))
        _ = representation_weight ρ τ g ^ 3 * ((∏ i, m (c i)) * ∏ i, m (c' i)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin])
  calc ‖∑ c, ∑ c', residue_character_sum_1 κ c * residue_character_sum_1 κ c' * ∏ i, E (c i) (c' i)‖
      ≤ ∑ c, ∑ c', ‖residue_character_sum_1 κ c‖ * ‖residue_character_sum_1 κ c'‖ * ∏ i, ‖E (c i) (c' i)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => (norm_sum_le _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun c' _ => ?_)))
        rw [norm_mul, norm_mul, norm_prod]
    _ ≤ representation_weight ρ τ g ^ 3 * 48 ^ 3 * ∑ c, ‖residue_character_sum_1 κ c‖ * ∏ i, m (c i) ^ 2 := key
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hm]
        exact Real.sq_sqrt (hpos _).le

theorem nontriangular_matrix_sq_bound (hU : weierstrass_reduction_condition) (hp : weierstrass_degree_bound_1 ≤ p)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : representation_condition ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    {g : SL(2, ZMod p)} (hlo_156 : g 1 0 ≠ 0) :
    representation_weight ρ τ g ^ 2 ≤ 48 ^ 2 * (10 ^ 4 * (1 + √(p / τ.im)) ^ 2 / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine modular_pairing_sq_le ρ τ g (by positivity) fun d d' => ?_
  have h1 := (hU p d τ hp hτ).1
  have h2 := (hU p d' τ hp hτ).1
  have h_loc_7661 := matrix_coefficient_bound_of_nontriangular hρ hlo_156 (fun x : ZMod p => modular_residue_value d τ x) (fun x : ZMod p => modular_residue_value d' τ x)
  set a := ∑ x : ZMod p, ‖modular_residue_value d τ x‖
  set b := ∑ x : ZMod p, ‖modular_residue_value d' τ x‖
  set u := 1 + √(p / τ.im)
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq : ‖star (fun x : ZMod p => modular_residue_value d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => modular_residue_value d τ x)‖ ^ 2 ≤
      a ^ 2 * b ^ 2 / p := by
    calc _ ≤ (a * b / √p) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_loc_7661 2
      _ = a ^ 2 * b ^ 2 / p := by rw [div_pow, Real.sq_sqrt hp0.le]; ring
  have hs1 : a ^ 2 ≤ 100 * u * complex_family_size (fun x : ZMod p => modular_residue_value d τ x) := h1
  have det_eq_weight_two_minor : b ^ 2 ≤ 100 * u * complex_family_size (fun x : ZMod p => modular_residue_value d' τ x) := h2
  have hu : 0 ≤ u := by positivity
  calc _ ≤ a ^ 2 * b ^ 2 / p := hsq
    _ ≤ (100 * u * complex_family_size (fun x : ZMod p => modular_residue_value d τ x)) *
          (100 * u * complex_family_size (fun x : ZMod p => modular_residue_value d' τ x)) / p := by
        gcongr
        · exact mul_nonneg (by positivity) (complex_family_size_nonneg _)
    _ = _ := by ring

theorem matrix_coefficient_bound (hW : weierstrass_uniformity_condition) (hU : weierstrass_reduction_condition) (hp : weierstrass_degree_bound_1 ≤ p)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : representation_condition ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hy' : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) (g : SL(2, ZMod p)) :
    representation_weight ρ τ g ^ 2 ≤ 48 ^ 2 * ((2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9 +
      ((modular_pairs p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
          fun v => g.1 *ᵥ v ∈ modular_pairs p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).card) / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine modular_pairing_sq_le ρ τ g (by positivity) fun d d' => ?_
  have h := modular_residue_transform_bound hW hU hp hρ hτ hy' d d' g
  rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
  linarith


end fueter_polya_assertion

end weierstrass_dedekind_criterion

end Corollaries_1
