module
public import P.FunctionalAnnihilatingModularRelations_M40471
public import P.ExistsEvenMatrixExpansion_M74370
import P.ExistsSeriesEvalQpowMul_M17568

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Linear

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [InvolutiveNeg ι] {H H' : ι → ι → ℂ} {v w : ι → ℂ}

private def complex_kernel (Z X : ι) : ℂ := (if X = Z then 1 else 0) - if X = -Z then 1 else 0

private theorem complex_kernel_sum (Z : ι) (w : ι → ℂ) : ∑ X, complex_kernel Z X * w X = w Z - w (-Z) := by
  simp [complex_kernel, sub_mul, Finset.sum_sub_distrib]

private theorem mul_vec_add_kernel_iff (hH : ∀ Z, H (-Z) = H Z) (wed_100 : ∀ Z, v (-Z) = v Z) :
    (Matrix.of fun Z X => H Z X + complex_kernel Z X) *ᵥ w = v ↔
      (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X * w X = v Z := by
  have key : ∀ Z, ((Matrix.of fun Z X => H Z X + complex_kernel Z X) *ᵥ w) Z =
      ∑ X, H Z X * w X + (w Z - w (-Z)) := fun Z => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
      complex_kernel_sum]
  refine ⟨fun h => ?_, fun h => funext fun Z => by rw [key, h.2, h.1, sub_self, add_zero]⟩
  have h1 : ∀ Z, ∑ X, H Z X * w X + (w Z - w (-Z)) = v Z := fun Z =>
    (key Z).symm.trans (congrFun h Z)
  have h2 : ∀ X, w (-X) = w X := fun X => by
    have ha := h1 X
    have hb := h1 (-X)
    rw [hH, wed_100, neg_neg] at hb
    linear_combination (hb - ha) / 2
  exact ⟨h2, fun Z => by simpa [h2] using h1 Z⟩

private theorem det_add_kernel_ne_zero_iff (hH : ∀ Z, H (-Z) = H Z) :
    (Matrix.of fun Z X => H Z X + complex_kernel Z X).det ≠ 0 ↔
      ∀ w : ι → ℂ, (∀ X, w (-X) = w X) → (∀ Z, ∑ X, H Z X * w X = 0) → w = 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [mul_vec_add_kernel_iff (v := 0) hH fun _ => rfl, Pi.zero_apply]
  push Not
  exact ⟨fun h w h1 h2 => by_contra fun h0 => (h w h0 h1).elim fun Z int_109 => int_109 (h2 Z),
    fun h w h0 h1 => by_contra fun hn => h0 (h w h1 (by simpa using hn))⟩

private theorem inv_mul_vec_eq_iff_even (hH : ∀ Z, H (-Z) = H Z) (wed_100 : ∀ Z, v (-Z) = v Z)
    (hD : (Matrix.of fun Z X => H Z X + complex_kernel Z X).det ≠ 0) :
    (Matrix.of fun Z X => H Z X + complex_kernel Z X)⁻¹ *ᵥ v = w ↔
      (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X * w X = v Z := by
  have hu := isUnit_iff_ne_zero.mpr hD
  rw [← mul_vec_add_kernel_iff hH wed_100]
  constructor <;> rintro rfl
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

private theorem even_transform_injective (hH : ∀ Z, H (-Z) = H Z) (h_le_7456 : ∀ Z, H' (-Z) = H' Z)
    (L : (ι → ℂ) → ι → ℂ) (hL : ∀ w Z, ∑ X, H' Z X * w X = ∑ X, H Z X * L w X)
    (heven : ∀ w, (∀ X, w (-X) = w X) → ∀ X, L w (-X) = L w X) (hinj : ∀ w, L w = 0 → w = 0)
    (hD : (Matrix.of fun Z X => H Z X + complex_kernel Z X).det ≠ 0) :
    (Matrix.of fun Z X => H' Z X + complex_kernel Z X).det ≠ 0 :=
  (det_add_kernel_ne_zero_iff h_le_7456).mpr fun w hw h0 =>
    hinj w ((det_add_kernel_ne_zero_iff hH).mp hD _ (heven w hw) fun Z => (hL w Z).symm.trans (h0 Z))

end Linear

section AnalyticDifferentials_1

open scoped Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ι → ℍ → ℂ} {V : ι → ℍ → ℂ}

private theorem mdiff_det (hM : ∀ i k, MDiff (M i k)) :
    MDiff fun τ : ℍ => (Matrix.of fun i k => M i k τ).det := by
  have : (fun τ : ℍ => (Matrix.of fun i k => M i k τ).det) =
      ∑ σ : Equiv.Perm ι, (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) * ∏ i, M (σ i) i := by
    funext τ
    simp [Matrix.det_apply', Finset.sum_apply, Finset.prod_apply]
  rw [this]
  exact MDifferentiable.sum fun σ _ =>
    mdifferentiable_const.mul (MDifferentiable.prod fun i _ => hM _ _)

private theorem mdifferentiable_at_inv_mul_vec (hM : ∀ i k, MDiff (M i k)) (hV : ∀ i, MDiff (V i))
    (k : ι) {τ : ℍ} (hτ : (Matrix.of fun i k => M i k τ).det ≠ 0) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun τ : ℍ => ((Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ) k) τ := by
  have : (fun τ : ℍ => ((Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ) k) =
      (fun τ : ℍ => (Matrix.of fun i k => M i k τ).det)⁻¹ *
        fun τ : ℍ => (Matrix.of fun i l => (if l = k then V i else M i l) τ).det := by
    funext τ
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec,
      ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul,
      Pi.mul_apply, Pi.inv_apply]
    congr 2
    ext i l
    by_cases h : l = k <;> simp [h]
  rw [this]
  refine ((mdiff_det hM τ).inv hτ).mul (mdiff_det (fun i l => ?_) τ)
  split_ifs
  exacts [hV i, hM i l]

end AnalyticDifferentials_1

section Series

open Function.Periodic

private theorem has_sum_shift_index {c : ℤ → ℂ} {A K : ℕ} (hc : ∀ m : ℤ, m < -(A : ℤ) → c m = 0)
    (hAK : A ≤ K) {q s : ℂ} (h : HasSum (fun n : ℕ => c ((n : ℤ) - A) * q ^ n) (q ^ A * s)) :
    HasSum (fun n : ℕ => c ((n : ℤ) - K) * q ^ n) (q ^ K * s) := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le hAK
  have hz : ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) * q ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hc _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  refine (hasSum_nat_add_iff' B).mp ?_
  rw [hz, sub_zero]
  convert h.mul_left (q ^ B) using 1
  · funext n
    rw [show ((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ) = (n : ℤ) - A by push_cast; ring, pow_add]
    ring
  · ring

private theorem has_sum_dilate_exponents {N : ℕ} (hN : 0 < N) {u : ℕ → ℂ} {q s : ℂ}
    (h : HasSum (fun k => u k * (q ^ N) ^ k) s) :
    HasSum (fun n => (if N ∣ n then u (n / N) else 0) * q ^ n) s := by
  refine ((mul_right_injective₀ hN.ne').hasSum_iff fun n hn => ?_).mp ?_
  · rw [ite_eq_right, zero_mul]
    rintro ⟨k, rfl⟩
    exact hn ⟨k, rfl⟩
  · convert h using 1
    funext k
    simp [Nat.mul_div_cancel_left k hN, pow_mul]

variable {ι : Type*} [Fintype ι] {N E : ℕ} {g : ℕ → ι → ℂ}

private def fourier_family_condition (N E : ℕ) (g : ℕ → ι → ℂ) (f : ι → ℍ → ℂ) (Ψ : ℍ → ℂ) : Prop :=
  ∃ (φ : ι → ℕ → ℂ) (ψ : ℕ → ℂ),
    (∀ k (τ : ℍ), HasSum (fun n => φ k n * qParam N τ ^ n) (qParam N τ ^ E * f k τ)) ∧
    (∀ τ : ℍ, HasSum (fun n => ψ n * qParam N τ ^ n) (qParam N τ ^ E * Ψ τ)) ∧
    ∀ n, ∑ k, ∑ m ∈ Finset.range (n + 1), φ k (n - m) * g m k = ψ n

private theorem fourier_family_condition.pol_100 {κ : Type*} [Fintype κ] {f : κ → ι → ℍ → ℂ} {Ψ : κ → ℍ → ℂ}
    (h : ∀ i, fourier_family_condition N E g (f i) (Ψ i)) (a : κ → ℂ) :
    fourier_family_condition N E g (fun k τ => ∑ i, a i * f i k τ) fun τ => ∑ i, a i * Ψ i τ := by
  choose φ ψ hφ hψ hg using h
  refine ⟨fun k n => ∑ i, a i * φ i k n, fun n => ∑ i, a i * ψ i n, fun k τ => ?_, fun τ => ?_,
    fun n => ?_⟩
  · simpa only [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (qParam N τ ^ E)] using
      hasSum_sum fun i (_ : i ∈ Finset.univ) => (hφ i k τ).mul_left (a i)
  · simpa only [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (qParam N τ ^ E)] using
      hasSum_sum fun i (_ : i ∈ Finset.univ) => (hψ i τ).mul_left (a i)
  · simp only [← hg, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

private theorem fourier_family_condition.expansion_add_kernel [DecidableEq ι] [InvolutiveNeg ι] {f : ι → ℍ → ℂ}
    {Ψ : ℍ → ℂ} (h : fourier_family_condition N E g f Ψ) (hg : ∀ m X, g m (-X) = g m X) (Z : ι) :
    fourier_family_condition N E g (fun X τ => f X τ + complex_kernel Z X) Ψ := by
  obtain ⟨φ, ψ, hφ, hψ, hfg⟩ := h
  refine ⟨fun X n => φ X n + (if n = E then 1 else 0) * complex_kernel Z X, ψ, fun X τ => ?_, hψ,
    fun n => ?_⟩
  · have h1 : HasSum (fun n => (if n = E then 1 else 0) * complex_kernel Z X * qParam N τ ^ n)
        (qParam N τ ^ E * complex_kernel Z X) := by
      convert hasSum_single (f := fun n => (if n = E then 1 else 0) * complex_kernel Z X * qParam N τ ^ n)
        E (fun n hn => by simp [hn]) using 1
      simp [mul_comm]
    simpa only [add_mul, mul_add] using (hφ X τ).add h1
  · simp only [add_mul, Finset.sum_add_distrib, hfg, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, complex_kernel_sum, hg, sub_self, mul_zero, Finset.sum_const_zero,
      add_zero]

end Series

variable {p : ℕ} [Fact p.Prime]

section Fourier

private theorem matrix_pairing_comm_2 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zmod_two_by_two_matrix_pairing X Y = zmod_two_by_two_matrix_pairing Y X := by
  simp [zmod_two_by_two_matrix_pairing, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem matrix_pairing_neg_left (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zmod_two_by_two_matrix_pairing (-X) Y = -zmod_two_by_two_matrix_pairing X Y := by
  simp [zmod_two_by_two_matrix_pairing]

private theorem sum_matrix_transform_swap (f w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    ∑ X, matrix_transform f X * w X = ∑ X, f X * matrix_transform w X := by
  simp only [matrix_transform, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
  rw [matrix_pairing_comm_2]
  ring

private theorem matrix_transform_even {w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hw : ∀ X, w (-X) = w X)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrix_transform w (-X) = matrix_transform w X := by
  unfold matrix_transform
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun Y => ?_
  rw [Equiv.neg_apply, hw, matrix_pairing_neg_left, matrix_pairing_comm_2 X (-Y), matrix_pairing_neg_left, matrix_pairing_comm_2 Y]

private theorem matrix_transform_twice (hL : matrix_fourier_inversion_and_hyperplane_sum)
    (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrix_transform (matrix_transform w) X = w (-X) := by
  rw [← (hL p).1 w X]
  simp only [matrix_transform, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => ?_
  ring

private theorem det_neg_two (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : (-X).det = X.det := by
  rw [Matrix.det_neg]
  simp

private theorem s_smul_s_smul (τ : ℍ) : ModularGroup.S • (ModularGroup.S • τ) = τ := by
  rw [modular_S_smul, modular_S_smul]
  ext
  simp

private theorem std_add_char_mul_neg (a : ZMod p) : ZMod.stdAddChar a * ZMod.stdAddChar (-a) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private theorem has_matrix_fourier_expansion.modular_translate_character {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : has_matrix_fourier_expansion F A c)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    F X (ModularGroup.T • τ) = ZMod.stdAddChar (-X.det) * F X τ := by
  obtain ⟨⟨-, hs⟩, -, hcong⟩ := h X
  have hζ : ∀ n : ℕ, prime_complex_parameter p ^ n = ZMod.stdAddChar (n : ZMod p) := fun n => by
    rw [prime_complex_parameter, ← AddChar.map_nsmul_eq_pow, nsmul_one]
  have h1 := hs (ModularGroup.T • τ)
  rw [q_param_prime_T] at h1
  have h2 := (hs τ).mul_left (ZMod.stdAddChar ((A : ZMod p) - X.det))
  have h3 : (prime_complex_parameter p * Function.Periodic.qParam p τ) ^ A * F X (ModularGroup.T • τ) =
      ZMod.stdAddChar ((A : ZMod p) - X.det) * (Function.Periodic.qParam p τ ^ A * F X τ) := by
    refine h1.unique ?_
    convert h2 using 1
    funext n
    by_cases hn : (((n : ℤ) - A : ℤ) : ZMod p) = -X.det
    · rw [mul_pow, hζ, show (A : ZMod p) - X.det = n by push_cast at hn; linear_combination -hn]
      ring
    · simp [hcong _ hn]
  have h4 : ZMod.stdAddChar (A : ZMod p) * Function.Periodic.qParam p τ ^ A ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul_eq_one (std_add_char_mul_neg _))
      (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))
  refine mul_left_cancel₀ h4 ?_
  rw [mul_pow, hζ, sub_eq_add_neg, AddChar.map_add_eq_mul] at h3
  linear_combination h3

end Fourier

section WeightedSequenceRelations

open Function.Periodic Filter
open scoped Manifold

variable {g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}

private theorem q_param_one_eq_pow_1 (z : ℂ) : qParam (1 : ℕ) z = qParam (p : ℝ) z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul, Nat.cast_one, Complex.ofReal_one,
    Complex.ofReal_natCast]
  congr 1
  field_simp

private theorem polynomial_fourier_support {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A d K : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hc : has_matrix_fourier_expansion F A c)
    (hg : ∀ (m : ℕ) X, (m : ZMod p) ≠ X.det → g m X = 0) {P : Polynomial ℂ} {b : ℕ → ℂ}
    (hb : has_fourier_expansion_2 1 d (fun τ => P.eval (modular_discriminant τ)) b)
    (h_loc_7251 : ∀ n : ℤ, matrix_coefficient_sum A c g n = if 0 ≤ n + d then n * b (n + d).toNat else 0)
    (hK : A + d ≤ K) : fourier_family_condition p (p * K) g F (upper_half_plane_eval P) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hAK : A ≤ p * K := (le_of_add_le_left hK).trans (Nat.le_mul_of_pos_left K hp)
  refine ⟨fun X n => c ((n : ℤ) - (p * K : ℕ)) X,
    fun n => if p ∣ n then matrix_coefficient_sum A c g (((n / p : ℕ) : ℤ) - K) else 0,
    fun X τ => has_sum_shift_index (c := fun m => c m X) (hc X).2.1 hAK ((hc X).1.2 τ), fun τ => ?_,
    fun n => ?_⟩
  · refine has_sum_dilate_exponents hp (u := fun k => matrix_coefficient_sum A c g ((k : ℤ) - K)) ?_
    rw [pow_mul, ← q_param_one_eq_pow_1]
    refine has_sum_shift_index (A := d) (fun m hm => ?_) (le_of_add_le_right hK) ?_
    · rw [h_loc_7251, ite_eq_right (by omega)]
    · simpa [h_loc_7251] using has_sum_upper_half_plane_eval hb τ
  · beta_reduce
    split_ifs with hn
    · obtain ⟨s, rfl⟩ := hn
      rw [Nat.mul_div_cancel_left s hp, matrix_coefficient_sum]
      refine Finset.sum_congr rfl fun X _ => ?_
      have h_le_997 : (A : ℤ) ≤ p * K := by exact_mod_cast hAK
      have hs : (0 : ℤ) ≤ p * s := by positivity
      have e : ((s : ℤ) - K) * p = p * s - p * K := by ring
      rw [e]
      symm
      refine (Finset.sum_subset (Finset.range_subset_range.mpr (by
        have : ((p * s : ℕ) : ℤ) = p * s := Nat.cast_mul p s
        omega)) fun m _ hm => ?_).trans (Finset.sum_congr rfl fun m hm => ?_)
      · rw [(hc X).2.1 _ (by simp only [Finset.mem_range] at hm; omega), zero_mul]
      · rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
        push_cast
        ring_nf
    · refine Finset.sum_eq_zero fun X _ => Finset.sum_eq_zero fun m hm => ?_
      by_cases hm' : (m : ZMod p) = X.det
      · rw [(hc X).2.2 _ fun h => hn ?_, zero_mul]
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))] at h
        push_cast at h
        rw [← ZMod.natCast_eq_zero_iff]
        rw [ZMod.natCast_self] at h
        linear_combination h + hm'
      · rw [hg m X hm', mul_zero]

private structure ModularFunctionFamily (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (Ψ : ℍ → ℂ) : Prop where
  mdiff_family : ∀ X, MDiff (f X)
  mdiff_psi : MDiff Ψ
  family_transform_s : ∀ X τ, f X (ModularGroup.S • τ) = matrix_transform (fun Y => f Y τ) X
  map_modular_translation : ∀ X τ, f X (ModularGroup.T • τ) = ZMod.stdAddChar (-X.det) * f X τ
  psi_transform_s : ∀ τ, Ψ (ModularGroup.S • τ) = (τ : ℂ) ^ 2 * Ψ τ
  psi_transform_t : ∀ τ, Ψ (ModularGroup.T • τ) = Ψ τ
  compatibility_condition_11 : ∀ᶠ K in atTop, fourier_family_condition p (p * K) g f Ψ

private theorem ModularFunctionFamily.pol_100 {κ : Type*} [Fintype κ]
    {f : κ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {Ψ : κ → ℍ → ℂ}
    (h : ∀ i, ModularFunctionFamily g (f i) (Ψ i)) (a : κ → ℂ) :
    ModularFunctionFamily g (fun X τ => ∑ i, a i * f i X τ) fun τ => ∑ i, a i * Ψ i τ where
  mdiff_family X := by
    convert MDifferentiable.sum fun i (_ : i ∈ Finset.univ) =>
      (mdifferentiable_const (c := a i)).mul ((h i).mdiff_family X) using 1
    funext τ
    simp
  mdiff_psi := by
    convert MDifferentiable.sum fun i (_ : i ∈ Finset.univ) =>
      (mdifferentiable_const (c := a i)).mul (h i).mdiff_psi using 1
    funext τ
    simp
  family_transform_s X τ := by
    simp only [(h _).family_transform_s, matrix_transform, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun i _ => by ring
  map_modular_translation X τ := by simp only [(h _).map_modular_translation, Finset.mul_sum, mul_left_comm (a _)]
  psi_transform_s τ := by simp only [(h _).psi_transform_s, Finset.mul_sum, mul_left_comm (a _)]
  psi_transform_t τ := by simp only [(h _).psi_transform_t]
  compatibility_condition_11 := (eventually_all.mpr fun i => (h i).compatibility_condition_11).mono fun _ hK => fourier_family_condition.pol_100 hK a

variable {lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ}

private theorem matrix_coeff_even_and_supported (homogeneous_pred : ∀ P ∈ matrix_relation_space p ⊔ modular_relation_submodule p, lam P = 0) :
    (∀ m X, complex_matrix_coefficient lam m (-X) = complex_matrix_coefficient lam m X) ∧
      ∀ (m : ℕ) X, (m : ZMod p) ≠ X.det → complex_matrix_coefficient lam m X = 0 := by
  refine ⟨fun m X => ?_, fun m X hm => ?_⟩
  · have := homogeneous_pred _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inr ⟨m, X, rfl⟩)))
    rw [map_sub, sub_eq_zero] at this
    rw [complex_matrix_coefficient, complex_matrix_coefficient, this]
  · rw [complex_matrix_coefficient, homogeneous_pred _ (Submodule.mem_sup_right
      (Submodule.subset_span (Or.inl ⟨m, X, hm, rfl⟩))), Rat.cast_zero]

private theorem modular_family_condition_3.modular_family_annihilation (hL : matrix_fourier_inversion_and_hyperplane_sum) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers) {a : ℕ → ℤ}
    (ha : has_fourier_expansion_2 1 1 modular_discriminant fun k => (a k : ℂ)) (ha0 : a 0 = 1)
    (homogeneous_pred : ∀ P ∈ matrix_relation_space p ⊔ modular_relation_submodule p, lam P = 0)
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : modular_family_condition_3 F) :
    ∃ P : Polynomial ℂ, ModularFunctionFamily (complex_matrix_coefficient lam) F (upper_half_plane_eval P) := by
  obtain ⟨A, c, hc⟩ := hF.1.1
  obtain ⟨P, b, hb, h_loc_7251⟩ := functional_annihilating_modular_relations h_mem_1851 ha ha0 lam homogeneous_pred hF hc
  exact ⟨P, fun X => (hc X).1.1, mdiff_upper_half_plane_eval hb.1, hF.1.2, hc.modular_translate_character,
    upper_half_plane_eval_S h_mem_1851 hb.1, upper_half_plane_eval_T h_mem_1851, (eventually_ge_atTop _).mono fun K hK =>
      polynomial_fourier_support hc (matrix_coeff_even_and_supported homogeneous_pred).2 hb h_loc_7251 hK⟩

private theorem matrix_relation_criterion (hL : matrix_fourier_inversion_and_hyperplane_sum) (hW : modular_torsion_coordinate_invariance)
    (hE : torsion_coordinate_fourier_expansion) (hG : torsion_fourier_coeff_galois_action) (hS : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant)
    (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers) {a : ℕ → ℤ} (ha : has_fourier_expansion_2 1 1 modular_discriminant fun k => (a k : ℂ)) (ha0 : a 0 = 1)
    (homogeneous_pred : ∀ P ∈ matrix_relation_space p ⊔ modular_relation_submodule p, lam P = 0) :
    ∃ (H : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
      (V : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ), (∀ Z, ModularFunctionFamily (complex_matrix_coefficient lam) (H Z) (V Z)) ∧
      (∀ Z, H (-Z) = H Z) ∧ (∀ Z, V (-Z) = V Z) ∧
      ∃ τ, (Matrix.of fun Z X => H Z X τ + complex_kernel Z X).det ≠ 0 := by
  obtain ⟨τ₁, hτ₁⟩ := h_mem_1851.1 1
  have key : ∀ v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ,
      ∃ (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (Ψ : ℍ → ℂ),
        (∀ X, v (-X) = v X) → ModularFunctionFamily (complex_matrix_coefficient lam) f Ψ ∧ ∀ X, f X τ₁ = v X := by
    intro v
    by_cases wed_100 : ∀ X, v (-X) = v X
    · obtain ⟨n, F, s, hF, hs⟩ := exists_even_matrix_expansion hW hE hG hS blo_104
        (τ₁ := τ₁) (by rw [hτ₁]; norm_num) (by rw [hτ₁]; norm_num) v wed_100
      choose P hP using fun i => (hF i).modular_family_annihilation hL h_mem_1851 ha ha0 homogeneous_pred
      exact ⟨_, _, fun _ => ⟨ModularFunctionFamily.pol_100 hP s, hs⟩⟩
    · exact ⟨0, 0, fun h => absurd h wed_100⟩
  choose f Ψ hf using key
  let v : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun Z X =>
    (if X = Z then 1 else 0) + if X = -Z then 1 else 0
  have wed_100 : ∀ Z X, v Z (-X) = v Z X := fun Z X => by
    simp only [v, neg_eq_iff_eq_neg (a := X), neg_neg, add_comm]
  have hv' : ∀ Z, v (-Z) = v Z := fun Z => funext fun X => by simp only [v, neg_neg, add_comm]
  refine ⟨fun Z => f (v Z), fun Z => Ψ (v Z), fun Z => (hf _ (wed_100 Z)).1,
    fun Z => congrArg f (hv' Z), fun Z => congrArg Ψ (hv' Z), τ₁, ?_⟩
  have : (Matrix.of fun Z X => f (v Z) X τ₁ + complex_kernel Z X) = Matrix.diagonal fun _ => 2 := by
    ext Z X
    rw [Matrix.of_apply, (hf _ (wed_100 Z)).2, Matrix.diagonal_apply]
    simp only [v, complex_kernel, eq_comm (a := Z)]
    split_ifs <;> norm_num
  rw [this, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => two_ne_zero

end WeightedSequenceRelations

open scoped Manifold in
theorem modular_relation_bound (hL : matrix_fourier_inversion_and_hyperplane_sum) (hW : modular_torsion_coordinate_invariance) (hE : torsion_coordinate_fourier_expansion) (hG : torsion_fourier_coeff_galois_action) (hS : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant)
    (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers) {a : ℕ → ℤ} (ha : has_fourier_expansion_2 1 1 modular_discriminant (fun k => (a k : ℂ))) (ha0 : a 0 = 1) (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (homogeneous_pred : ∀ P ∈ matrix_relation_space p ⊔ modular_relation_submodule p, lam P = 0) :
    ∃ (D : ℍ → ℂ) (G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ), MDiff D ∧ (∃ τ, D τ ≠ 0) ∧
      (∀ X τ, D τ ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G X) τ) ∧
      (∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0) ∧ (∀ τ, D τ ≠ 0 ↔ D (ModularGroup.T • τ) ≠ 0) ∧
      (∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
        (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-zmod_two_by_two_matrix_pairing X Y) * G Y τ)) ∧
      (∀ X τ, D τ ≠ 0 → G X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G X τ) ∧
      (∀ F, modular_family_condition_3 F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
        ∑ X, F X τ * G X τ = upper_half_plane_eval P τ) ∧
      ∃ y₀ : ℝ, ∀ τ : ℍ, y₀ < τ.im → D τ ≠ 0 ∧
        ∀ X, HasSum (fun m => complex_matrix_coefficient lam m X * Function.Periodic.qParam p τ ^ m) (G X τ) := by
  obtain ⟨H, V, analytic_polynomial_condition_94, hH, hV, τ₀, h_loc_6163⟩ :=
    matrix_relation_criterion hL hW hE hG hS blo_104 h_mem_1851 ha ha0 homogeneous_pred
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_le_7456 : ∀ τ Z, (fun X => H (-Z) X τ) = fun X => H Z X τ := fun τ Z => by rw [hH]
  have hme_100 : ∀ τ w, (Matrix.of fun Z X => H Z X τ + complex_kernel Z X).det ≠ 0 →
      ((Matrix.of fun Z X => H Z X τ + complex_kernel Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w ↔
        (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X τ * w X = V Z τ) :=
    fun τ w => inv_mul_vec_eq_iff_even (h_le_7456 τ) fun Z => congrFun (hV Z) τ
  have hM : ∀ Z X, MDiff fun τ => H Z X τ + complex_kernel Z X := fun Z X =>
    ((analytic_polynomial_condition_94 Z).mdiff_family X).add mdifferentiable_const
  obtain ⟨K, hK⟩ := (Filter.eventually_all.mpr fun Z => (analytic_polynomial_condition_94 Z).compatibility_condition_11).exists
  choose μ ν hμ hν hg using fun Z => (hK Z).expansion_add_kernel (matrix_coeff_even_and_supported homogeneous_pred).1 Z
  have h_loc_12359 : ∀ τ w Z, ∑ X, H Z X (ModularGroup.S • τ) * w X = ∑ X, H Z X τ * matrix_transform w X :=
    fun τ w Z => by simp only [(analytic_polynomial_condition_94 Z).family_transform_s, sum_matrix_transform_swap]
  have h_loc_1859 : ∀ (τ : ℍ) (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) Z,
      ∑ X, H Z X (ModularGroup.T • τ) * (ZMod.stdAddChar X.det * w X) = ∑ X, H Z X τ * w X :=
    fun τ w Z => Finset.sum_congr rfl fun X _ => by
      rw [(analytic_polynomial_condition_94 Z).map_modular_translation]
      linear_combination H Z X τ * w X * std_add_char_mul_neg X.det
  have eva_108 : ∀ b : ZMod p, ZMod.stdAddChar b ≠ 0 := fun b =>
    left_ne_zero_of_mul_eq_one (std_add_char_mul_neg b)
  have h_mem_2232 : ∀ τ, (Matrix.of fun Z X => H Z X τ + complex_kernel Z X).det ≠ 0 →
      (Matrix.of fun Z X => H Z X (ModularGroup.S • τ) + complex_kernel Z X).det ≠ 0 := fun τ =>
    even_transform_injective (h_le_7456 τ) (h_le_7456 _) matrix_transform (h_loc_12359 τ) (fun _ => matrix_transform_even)
      fun w hw => funext fun X => by
        have := matrix_transform_twice hL w (-X)
        rw [hw, neg_neg] at this
        simpa [matrix_transform] using this.symm
  have h_loc_10976 : ∀ τ, (Matrix.of fun Z X => H Z X τ + complex_kernel Z X).det ≠ 0 ↔
      (Matrix.of fun Z X => H Z X (ModularGroup.T • τ) + complex_kernel Z X).det ≠ 0 := fun τ =>
    ⟨even_transform_injective (h_le_7456 τ) (h_le_7456 _) (fun w X => ZMod.stdAddChar (-X.det) * w X)
      (fun w Z => Finset.sum_congr rfl fun X _ => by rw [(analytic_polynomial_condition_94 Z).map_modular_translation]; ring)
      (fun w hw X => by rw [hw, det_neg_two])
      fun w hw => funext fun X => (mul_eq_zero.mp (congrFun hw X)).resolve_left (eva_108 _),
    even_transform_injective (h_le_7456 _) (h_le_7456 τ) (fun w X => ZMod.stdAddChar X.det * w X)
      (fun w Z => (h_loc_1859 τ w Z).symm) (fun w hw X => by rw [hw, det_neg_two])
      fun w hw => funext fun X => (mul_eq_zero.mp (congrFun hw X)).resolve_left (eva_108 _)⟩
  refine ⟨fun τ => (Matrix.of fun Z X => H Z X τ + complex_kernel Z X).det,
    fun X τ => ((Matrix.of fun Z X => H Z X τ + complex_kernel Z X)⁻¹ *ᵥ fun Z => V Z τ) X,
    mdiff_det hM, ⟨τ₀, h_loc_6163⟩,
    fun X τ hτ => mdifferentiable_at_inv_mul_vec hM (fun Z => (analytic_polynomial_condition_94 Z).mdiff_psi) X hτ,
    fun τ => ⟨h_mem_2232 τ, fun h => by simpa only [s_smul_s_smul] using h_mem_2232 _ h⟩, h_loc_10976,
    fun X τ hτ => ?_, fun X τ hτ => ?_, fun F hF => ?_, matrix_fourier_convolution hp hμ hν hg h_loc_6163⟩
  · obtain ⟨heven, h_loc_7251⟩ := (hme_100 τ _ hτ).mp rfl
    beta_reduce
    generalize (Matrix.of fun Z X => H Z X τ + complex_kernel Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w at *
    have := (hme_100 _ (fun X => (τ : ℂ) ^ 2 * matrix_transform w X) (h_mem_2232 τ hτ)).mpr
      ⟨fun X => by rw [matrix_transform_even heven], fun Z => by
        simp only [mul_left_comm _ ((τ : ℂ) ^ 2), ← Finset.mul_sum]
        rw [h_loc_12359, (analytic_polynomial_condition_94 Z).psi_transform_s, ← h_loc_7251]
        simp only [matrix_transform_twice hL, heven]⟩
    rw [this]
    beta_reduce
    rw [← matrix_transform_even heven, matrix_transform]
    simp only [matrix_pairing_neg_left]
  · obtain ⟨heven, h_loc_7251⟩ := (hme_100 τ _ hτ).mp rfl
    beta_reduce
    generalize (Matrix.of fun Z X => H Z X τ + complex_kernel Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w at *
    exact congrFun ((hme_100 _ (fun X => ZMod.stdAddChar X.det * w X) ((h_loc_10976 τ).mp hτ)).mpr
      ⟨fun X => by rw [heven, det_neg_two], fun Z => by rw [h_loc_1859, h_loc_7251, (analytic_polynomial_condition_94 Z).psi_transform_t]⟩) X
  · obtain ⟨P, hP⟩ := hF.modular_family_annihilation hL h_mem_1851 ha ha0 homogeneous_pred
    obtain ⟨K', φ, ψ, hφ, hψ, hfg⟩ := hP.compatibility_condition_11.exists
    exact ⟨P, fun τ hτ => matrix_fourier_convolution_identity hp hμ hν hg hφ hψ hfg hτ⟩

end Corollaries_1
