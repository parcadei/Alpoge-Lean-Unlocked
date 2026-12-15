module
public import P.PeriodMatrixFactor_M88359

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.multivariate_height_bound
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel Finset

section Bounds
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ)

theorem abs_value_bound_mono {N N' : ℕ} {x : F} {B B' : ℝ} (h : abs_value_bound w N x B) (hN : N ≤ N')
    (hB : B ≤ B') (h0 : 0 ≤ B) : abs_value_bound w N' x B' :=
  ⟨h.1.trans (mul_le_mul (by exact_mod_cast hN) hB h0 (Nat.cast_nonneg _)),
    fun hw => (h.2 hw).trans hB⟩

theorem abs_value_bound_one {x : F} {B : ℝ} (h : w x ≤ B) : abs_value_bound w 1 x B :=
  ⟨by simpa using h, fun _ => h⟩

theorem abs_value_bound_of_le_one {N : ℕ} {x : F} {B : ℝ} (h : w x ≤ 1) (hN : 1 ≤ N) (hB : 1 ≤ B) :
    abs_value_bound w N x B :=
  abs_value_bound_mono w (abs_value_bound_one w h) hN hB zero_le_one

theorem abs_value_bound_mul {N N' : ℕ} {x y : F} {B B' : ℝ} (hx : abs_value_bound w N x B)
    (hy : abs_value_bound w N' y B') : abs_value_bound w (N * N') (x * y) (B * B') := by
  refine ⟨?_, fun hw => ?_⟩
  · rw [map_mul]
    calc w x * w y ≤ (N * B) * (N' * B') :=
          mul_le_mul hx.1 hy.1 (w.nonneg _) ((w.nonneg _).trans hx.1)
      _ = ((N * N' : ℕ) : ℝ) * (B * B') := by push_cast; ring
  · rw [map_mul]
    exact mul_le_mul (hx.2 hw) (hy.2 hw) (w.nonneg _) ((w.nonneg _).trans (hx.2 hw))

theorem abs_value_bound_sum {ι : Type} (s : Finset ι) {N : ℕ} (x : ι → F) {B : ℝ} (h0 : 0 ≤ B)
    (h : ∀ i ∈ s, abs_value_bound w N (x i) B) : abs_value_bound w (s.card * N) (∑ i ∈ s, x i) B := by
  refine ⟨?_, fun hw => ?_⟩
  · calc w (∑ i ∈ s, x i) ≤ ∑ i ∈ s, w (x i) := AbsoluteValue.sum_le w s x
      _ ≤ ∑ _i ∈ s, (N * B : ℝ) := Finset.sum_le_sum fun i hi => (h i hi).1
      _ = ((s.card * N : ℕ) : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
  · classical
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hw _ _).trans (sup_le ((h a (mem_insert_self a s)).2 hw)
        (ih fun i hi => h i (mem_insert_of_mem hi)))

theorem abs_value_bound_cancel {N : ℕ} {x ρ : F} {B B' : ℝ} (hρ : ρ ≠ 0) (h : abs_value_bound w N (ρ * x) B')
    (hB : B' = w ρ * B) : abs_value_bound w N x B := by
  have hp : 0 < w ρ := w.pos hρ
  subst hB
  obtain ⟨h1, h2⟩ := h
  rw [map_mul] at h1 h2
  refine ⟨?_, fun hw => ?_⟩
  · rw [mul_left_comm] at h1
    exact le_of_mul_le_mul_left h1 hp
  · exact le_of_mul_le_mul_left (h2 hw) hp

theorem abs_bound_eval (p : F[X]) {n : ℕ} {z : F} {ν : ℝ} (hn : p.natDegree ≤ n)
    (hp : ∀ j, w (p.coeff j) ≤ ν) (hz : w z ≤ 1) (hν : 0 ≤ ν) : abs_value_bound w (n + 1) (p.eval z) ν := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  have := abs_value_bound_sum w (Finset.range (n + 1)) (fun i => p.coeff i * z ^ i) hν fun i _ =>
    abs_value_bound_one w (by
      rw [map_mul, map_pow]
      calc w (p.coeff i) * w z ^ i ≤ ν * 1 :=
            mul_le_mul (hp i) (pow_le_one₀ (w.nonneg _) hz) (by positivity) hν
        _ = ν := mul_one ν)
  simpa using this

theorem abs_bound_of_scaled_quotient {N N₂ : ℕ} {x d u : F} {B B₂ : ℝ} (h : abs_value_bound w N x (B * w d))
    (hu : abs_value_bound w N₂ u B₂) (hu0 : u ≠ 0) (hB : 0 ≤ B) :
    abs_value_bound w (N * N₂) x (B * B₂ * w (d / u)) := by
  have hd : w d = w (d / u) * w u := by rw [← map_mul, div_mul_cancel₀ d hu0]
  rw [hd] at h
  refine ⟨?_, fun hw => ?_⟩
  · calc w x ≤ N * (B * (w (d / u) * w u)) := h.1
      _ ≤ N * (B * (w (d / u) * (N₂ * B₂))) := by gcongr; exact hu.1
      _ = ((N * N₂ : ℕ) : ℝ) * (B * B₂ * w (d / u)) := by push_cast; ring
  · calc w x ≤ B * (w (d / u) * w u) := h.2 hw
      _ ≤ B * (w (d / u) * B₂) := by gcongr; exact hu.2 hw
      _ = B * B₂ * w (d / u) := by ring

theorem abs_add_one_eq_one {x : F} (hw : IsNonarchimedean w) (hx : w x < 1) : w (x + 1) = 1 := by
  apply le_antisymm
  · exact (hw x 1).trans (sup_le hx.le (by simp))
  · by_contra hlt'
    have hlt := lt_of_not_ge hlt'
    have h1 : w ((x + 1) + -x) ≤ w (x + 1) ⊔ w (-x) := hw _ _
    rw [map_neg_eq_map, add_neg_cancel_comm, map_one] at h1
    exact absurd h1 (not_le.2 (sup_lt_iff.2 ⟨hlt, hx⟩))

theorem abs_value_bound_double_sum {m n G₃ : ℕ} {ι : Type} [Fintype ι] {z : F} {ν M : ℝ}
    (c : Fin (m + 1) → ι → F[X]) (e : Fin (m + 1) → F) (v : ι → F) (hz : w z ≤ 1) (hν : 1 ≤ ν)
    (hc : ∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν)
    (he : ∀ l, abs_value_bound w G₃ (e l) (ν ^ G₃)) (wed_100 : ∀ i, w (v i) ≤ M) (hM : 0 ≤ M) :
    abs_value_bound w ((m + 1) * (Fintype.card ι * ((n + 1) * G₃ * 1))) (∑ l, ∑ i, (c l i).eval z * e l * v i)
      (ν * ν ^ G₃ * M) := by
  have h_loc_5653 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
  have hB : 0 ≤ ν * ν ^ G₃ * M := by positivity
  have := abs_value_bound_sum w univ _ hB fun l _ => abs_value_bound_sum w univ _ hB fun i _ =>
    abs_value_bound_mul w (abs_value_bound_mul w (abs_bound_eval w (c l i) (hc l i).1 (hc l i).2 hz h_loc_5653) (he l))
      (abs_value_bound_one w (wed_100 i))
  simpa using this
end Bounds

section Values
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def point_admissibility (O : poi_100 F K) : Prop := ∃ φ : O.1 →+* F, (∀ f : O.1, φ f = value_1 O f) ∧
  (∀ c : F, value_1 O (algebraMap F K c) = c) ∧ ∀ f, value_1 O f ≠ 0 → f⁻¹ ∈ O.1

variable {O : poi_100 F K}

theorem value_derivation_add (hO : point_admissibility O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    value_1 O (f + g) = value_1 O f + value_1 O g := by
  obtain ⟨φ, hφ, -⟩ := hO
  have := map_add φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at this
  exact this

theorem theta_eq_base_mul_eval (hO : point_admissibility O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    value_1 O (f * g) = value_1 O f * value_1 O g := by
  obtain ⟨φ, hφ, -⟩ := hO
  have := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at this
  exact this

theorem homogeneous_coeff_scalar_tower (hO : point_admissibility O) (c : F) : value_1 O (algebraMap F K c) = c := by
  obtain ⟨-, -, h, -⟩ := hO
  exact h c

theorem sum_derivation_det_eq_zero (hO : point_admissibility O) : value_1 O 0 = 0 := by
  simpa using homogeneous_coeff_scalar_tower hO 0

theorem value_one_1 (hO : point_admissibility O) : value_1 O 1 = 1 := by
  simpa using homogeneous_coeff_scalar_tower hO 1

theorem theta_evaluation_formula (hO : point_admissibility O) {f : K} (hf : f ∈ O.1) (n : ℕ) :
    value_1 O (f ^ n) = value_1 O f ^ n := by
  induction n with
  | zero => simpa using value_one_1 hO
  | succ n ih => rw [pow_succ, theta_eq_base_mul_eval hO (pow_mem hf n) hf, ih, pow_succ]

theorem function_field_specialization (hO : point_admissibility O) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ value_1 O (∑ i ∈ s, f i) = ∑ i ∈ s, value_1 O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sum_derivation_det_eq_zero hO
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (mem_insert_of_mem hi)
    have period_pairing_add_left_1 := hf a (mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem period_pairing_add_left_1 ih'.1, by rw [value_derivation_add hO period_pairing_add_left_1 ih'.1, ih'.2]⟩

theorem value_inv_of_ne_zero (hO : point_admissibility O) {f : K} (hf : f ∈ O.1) (h : value_1 O f ≠ 0) :
    f⁻¹ ∈ O.1 ∧ value_1 O f⁻¹ = (value_1 O f)⁻¹ := by
  have hi : f⁻¹ ∈ O.1 := by
    obtain ⟨-, -, -, h'⟩ := hO
    exact h' f h
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact h (sum_derivation_det_eq_zero hO)
  refine ⟨hi, ?_⟩
  have := theta_eq_base_mul_eval hO hf hi
  rw [mul_inv_cancel₀ eq_zero_of_rat_mul_integral, value_one_1 hO] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem derivation_vanishes_of_empty_support (hO : point_admissibility O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1)
    (h : value_1 O g ≠ 0) : value_1 O (f / g) = value_1 O f / value_1 O g := by
  obtain ⟨hi, wed_100⟩ := value_inv_of_ne_zero hO hg h
  rw [div_eq_mul_inv, theta_eq_base_mul_eval hO hf hi, wed_100, div_eq_mul_inv]

theorem formal_series_relation_aeval_and_value (hO : point_admissibility O) {x : K} (hx : x ∈ O.1) (p : F[X]) :
    aeval x p ∈ O.1 ∧ value_1 O (aeval x p) = p.eval (value_1 O x) := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · simpa using And.intro (O.2.1 a) (homogeneous_coeff_scalar_tower hO a)
  · rw [map_add, eval_add]
    exact ⟨add_mem hp.1 hq.1, by rw [value_derivation_add hO hp.1 hq.1, hp.2, hq.2]⟩
  · have e : aeval x (C a * X ^ (n + 1)) = aeval x (C a * X ^ n) * x := by
      simp [pow_succ, mul_assoc]
    have e' : (C a * X ^ (n + 1)).eval (value_1 O x) =
        (C a * X ^ n).eval (value_1 O x) * value_1 O x := by
      simp [pow_succ, mul_assoc]
    rw [e, e']
    exact ⟨mul_mem h.1 hx, by rw [theta_eq_base_mul_eval hO h.1 hx, h.2]⟩

theorem value_double_sum_aeval (hO : point_admissibility O) {ι : Type} [Fintype ι] {m : ℕ} {x : K} (hx : x ∈ O.1)
    (c : Fin (m + 1) → ι → F[X]) (e : Fin (m + 1) → K) (v : ι → K) (he : ∀ l, e l ∈ O.1)
    (wed_100 : ∀ i, v i ∈ O.1) :
    value_1 O (∑ l, ∑ i, aeval x (c l i) * e l * v i) =
      ∑ l, ∑ i, (c l i).eval (value_1 O x) * value_1 O (e l) * value_1 O (v i) := by
  have h_loc_5629 : ∀ l i, aeval x (c l i) * e l * v i ∈ O.1 ∧
      value_1 O (aeval x (c l i) * e l * v i) =
        (c l i).eval (value_1 O x) * value_1 O (e l) * value_1 O (v i) := by
    intro l i
    have h1 := formal_series_relation_aeval_and_value hO hx (c l i)
    refine ⟨mul_mem (mul_mem h1.1 (he l)) (wed_100 i), ?_⟩
    rw [theta_eq_base_mul_eval hO (mul_mem h1.1 (he l)) (wed_100 i), theta_eq_base_mul_eval hO h1.1 (he l), h1.2]
  have height_bihomogeneous_le : ∀ l, (∑ i, aeval x (c l i) * e l * v i) ∈ O.1 ∧
      value_1 O (∑ i, aeval x (c l i) * e l * v i) =
        ∑ i, (c l i).eval (value_1 O x) * value_1 O (e l) * value_1 O (v i) := by
    intro l
    obtain ⟨h1, h2⟩ := function_field_specialization hO univ _ fun i _ => (h_loc_5629 l i).1
    exact ⟨h1, by rw [h2]; exact Finset.sum_congr rfl fun i _ => (h_loc_5629 l i).2⟩
  obtain ⟨-, h2⟩ := function_field_specialization hO univ _ fun l _ => (height_bihomogeneous_le l).1
  rw [h2]
  exact Finset.sum_congr rfl fun l _ => (height_bihomogeneous_le l).2
end Values

section weighted_congruence_relation
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem ht_nonneg_of_number_field (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem height_le_of_zero_or_one {x : F} {H : ℝ} (hx : x = 0 ∨ x = 1) (hH : 0 ≤ H) :
    ht x ≤ H := by
  rcases hx with rfl | rfl <;> simpa [ht, Height.logHeight₁_zero, Height.logHeight₁_one] using hH

theorem submodule_limit_model_mono_1 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : SubmoduleLimitModel F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : SubmoduleLimitModel F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_13737, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_le_2249.trans hg,
    fun i j => (h_loc_13737 i j).trans hH, fun j => (hBc j).trans hH, he⟩

theorem exists_submodule_limit_model_3 {t y : K} {g : ℕ} {H : ℝ} (hg : 1 ≤ g) (hH : 0 ≤ H) : SubmoduleLimitModel F t y g H t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp [hg]
  · apply height_le_of_zero_or_one _ hH
    rw [coeff_C]
    split_ifs
    · rw [coeff_X]
      split_ifs <;> simp
    · simp
  · apply height_le_of_zero_or_one _ hH
    rw [coeff_one]
    split_ifs <;> simp

theorem submodule_limit_model_inv_pow {t y : K} {g : ℕ} {H : ℝ} (exc_101 : t ≠ 0) {n : ℕ} (hn : n ≤ g)
    (hH : 0 ≤ H) : SubmoduleLimitModel F t y g H (t ^ n)⁻¹ := by
  refine ⟨1, X ^ n, pow_ne_zero _ X_ne_zero, ⟨by simp, fun i => ?_⟩, by simpa using hn,
    fun i j => ?_, fun j => ?_, by simp [exc_101]⟩
  · rw [coeff_one]
    split_ifs <;> simp
  · apply height_le_of_zero_or_one _ hH
    rw [coeff_one]
    split_ifs
    · rw [coeff_one]
      split_ifs <;> simp
    · simp
  · apply height_le_of_zero_or_one _ hH
    rw [coeff_X_pow]
    split_ifs <;> simp
end weighted_congruence_relation

section Point
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem residue_monomial_bound (𝓑 : Med_100 F K) {O : poi_100 F K} (hO : point_admissibility O)
    (w : AbsoluteValue F ℝ) {ν : ℝ} (hν : 1 ≤ ν) {n G₃ : ℕ} {x r : K} (hx : x ∈ O.1)
    (hxw : w (value_1 O x) ≤ 1) (hr : r ∈ O.1) (hr0 : value_1 O r ≠ 0) (e : Fin (𝓑.m + 1) → K)
    (he : ∀ l, e l ∈ O.1 ∧ abs_value_bound w G₃ (value_1 O (e l)) (ν ^ G₃)) (gen v : Option (Fin (𝓑.m + 1)) → K)
    (hgen : ∀ i, gen i ∈ O.1 ∧ 𝓑.D (gen i) ∈ O.1 ∧ abs_value_bound w G₃ (value_1 O (gen i)) (ν ^ G₃))
    (wed_100 : ∀ i, v i ∈ O.1 ∧ w (value_1 O (v i)) = w (value_1 O r) * w (value_1 O (𝓑.D (gen i))))
    (hpos : ∃ i, value_1 O (𝓑.D (gen i)) ≠ 0) (eva_108 : ∀ i, 𝓑.D (gen i) ≠ 0 → value_1 O (gen i) ≠ 0)
    (h_loc_7349 : ∀ a, 𝓑.s a ∈ O.1) (h_mem_566 : ∀ a b, 𝓑.period_matrix_factor a b ∈ O.1)
    (hs : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν) ∧
        r * 𝓑.s a = ∑ l, ∑ i, aeval x (c l i) * e l * v i)
    (hW : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
        Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν) ∧
        r ^ 3 * 𝓑.period_matrix_factor a b = ∑ l, ∑ i, aeval x (c l i) * e l * triple_coordinate v i) :
    ∃ i, 𝓑.D (gen i) ≠ 0 ∧
      (∀ a, abs_value_bound w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((n + 1) * G₃ * 1)) * G₃) (value_1 O (𝓑.s a))
        (ν ^ (1 + G₃ + G₃) * w (value_1 O (𝓑.D (gen i) / gen i)))) ∧
      (ν = 1 → IsNonarchimedean w → ∃ u, (u = gen i ∨ u = gen i + 1) ∧ w (value_1 O u) = 1 ∧
        𝓑.D u = 𝓑.D (gen i) ∧ ∀ a b, w (value_1 O (𝓑.s a)) ≤ w (value_1 O (𝓑.D u)) ∧
          w (value_1 O (𝓑.period_matrix_factor a b)) ≤ w (value_1 O (𝓑.D u)) ^ 3) := by
  classical
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image univ (fun i => w (value_1 O (𝓑.D (gen i)))) univ_nonempty
  obtain ⟨i₁, hi₁⟩ := hpos
  have hM : 0 < w (value_1 O (𝓑.D (gen i₀))) := lt_of_lt_of_le (w.pos hi₁) (hmax i₁ (mem_univ _))
  have hD0 : 𝓑.D (gen i₀) ≠ 0 := by
    intro h
    rw [h, sum_derivation_det_eq_zero hO, map_zero] at hM
    exact lt_irrefl _ hM
  have hg0 := eva_108 i₀ hD0
  have hrw : 0 < w (value_1 O r) := w.pos hr0
  have h_loc_5876 : ∀ i, w (value_1 O (v i)) ≤ w (value_1 O r) * w (value_1 O (𝓑.D (gen i₀))) := fun i => by
    rw [(wed_100 i).2]
    exact mul_le_mul_of_nonneg_left (hmax i (mem_univ _)) hrw.le
  have h_loc_5653 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
  have complex_function_pairing : ∀ a, abs_value_bound w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((n + 1) * G₃ * 1))) (value_1 O (𝓑.s a))
      (ν * ν ^ G₃ * w (value_1 O (𝓑.D (gen i₀)))) := by
    intro a
    obtain ⟨c, hc, heq⟩ := hs a
    have h2 := abs_value_bound_double_sum w c (fun l => value_1 O (e l)) (fun i => value_1 O (v i)) hxw hν hc
      (fun l => (he l).2) h_loc_5876 (by positivity)
    rw [← value_double_sum_aeval hO hx c e v (fun l => (he l).1) (fun i => (wed_100 i).1), ← heq,
      theta_eq_base_mul_eval hO hr (h_loc_7349 a), Fintype.card_option, Fintype.card_fin] at h2
    exact abs_value_bound_cancel w hr0 h2 (by ring)
  refine ⟨i₀, hD0, fun a => ?_, fun h1 hw => ?_⟩
  · have := abs_bound_of_scaled_quotient w (complex_function_pairing a) (hgen i₀).2.2 hg0 (by positivity)
    rw [← derivation_vanishes_of_empty_support hO (hgen i₀).2.1 (hgen i₀).1 hg0] at this
    have hp : ν ^ (1 + G₃ + G₃) = ν * ν ^ G₃ * ν ^ G₃ := by ring
    rw [hp]
    exact this
  · subst h1
    have h_loc_18451 : w (value_1 O (gen i₀)) ≤ 1 := by simpa using (hgen i₀).2.2.2 hw
    have h_loc_6303 : ∀ a, w (value_1 O (𝓑.s a)) ≤ w (value_1 O (𝓑.D (gen i₀))) := fun a => by
      simpa using (complex_function_pairing a).2 hw
    have hwr : ∀ a b, w (value_1 O (𝓑.period_matrix_factor a b)) ≤ w (value_1 O (𝓑.D (gen i₀))) ^ 3 := by
      intro a b
      obtain ⟨c, hc, heq⟩ := hW a b
      have hX : 0 ≤ w (value_1 O r) * w (value_1 O (𝓑.D (gen i₀))) := by positivity
      have trace_bound_of_entry_bounds : ∀ i, triple_coordinate v i ∈ O.1 ∧
          w (value_1 O (triple_coordinate v i)) ≤ (w (value_1 O r) * w (value_1 O (𝓑.D (gen i₀)))) ^ 3 := by
        intro i
        have hei_103 := mul_mem (wed_100 i.1).1 (wed_100 i.2.1).1
        refine ⟨mul_mem hei_103 (wed_100 i.2.2).1, ?_⟩
        simp only [triple_coordinate]
        rw [theta_eq_base_mul_eval hO hei_103 (wed_100 i.2.2).1, theta_eq_base_mul_eval hO (wed_100 i.1).1 (wed_100 i.2.1).1, map_mul,
          map_mul, pow_three, ← mul_assoc]
        exact mul_le_mul (mul_le_mul (h_loc_5876 _) (h_loc_5876 _) (w.nonneg _) hX) (h_loc_5876 _) (w.nonneg _)
          (mul_nonneg hX hX)
      have h2 := abs_value_bound_double_sum w c (fun l => value_1 O (e l))
        (fun i => value_1 O (triple_coordinate v i)) hxw le_rfl hc (fun l => (he l).2)
        (fun i => (trace_bound_of_entry_bounds i).2) (by positivity)
      rw [← value_double_sum_aeval hO hx c e _ (fun l => (he l).1) (fun i => (trace_bound_of_entry_bounds i).1), ← heq,
        theta_eq_base_mul_eval hO (pow_mem hr 3) (h_mem_566 a b), theta_evaluation_formula hO hr] at h2
      exact (abs_value_bound_cancel w (pow_ne_zero 3 hr0) h2 (B := w (value_1 O (𝓑.D (gen i₀))) ^ 3)
        (by rw [map_pow]; ring)).2 hw
    rcases eq_or_lt_of_le h_loc_18451 with h | h
    · exact ⟨gen i₀, .inl rfl, h, rfl, fun a b => ⟨h_loc_6303 a, hwr a b⟩⟩
    · have hD1 : 𝓑.D (gen i₀ + 1) = 𝓑.D (gen i₀) := by
        rw [map_add, Derivation.map_one_eq_zero, add_zero]
      refine ⟨gen i₀ + 1, .inr rfl, ?_, hD1, fun a b => ?_⟩
      · rw [value_derivation_add hO (hgen i₀).1 (one_mem _), value_one_1 hO]
        exact abs_add_one_eq_one w hw h
      · rw [hD1]
        exact ⟨h_loc_6303 a, hwr a b⟩
end Point

end Corollaries_1.Curves_1.multivariate_height_bound
