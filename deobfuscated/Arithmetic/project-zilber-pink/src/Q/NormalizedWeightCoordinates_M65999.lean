module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Order.Monoid.Prod

@[expose] public section

namespace PadicComplexValuation.M
open Filter Topology Set

def is_metric_interpolant {Y : Type} (d : Y → Y → ℝ) (x y : Y) (r : ℝ) (c : Y) : Prop :=
  d x c = r * d x y ∧ d c y = (1 - r) * d x y

structure PseudometricClassLaws (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) : Prop where
  self : ∀ {Y d}, S Y d → ∀ x, d x x = 0
  comm : ∀ {Y d}, S Y d → ∀ x y, d x y = d y x
  exi_200 : ∀ {Y d}, S Y d → ∀ x y z, d x z ≤ d x y + d y z
  pull : ∀ {X Y d}, S Y d → ∀ f : X → Y, S X fun a b => d (f a) (f b)
  scale : ∀ {Y d}, S Y d → ∀ s : ℝ, 0 < s → S Y fun a b => s * d a b
  lim : ∀ {Y ι : Type} {d} (F : Filter ι) [F.NeBot] (e : ι → Y → Y → ℝ), (∀ i, S Y (e i)) →
    (∀ a b, Tendsto (fun i => e i a b) F (𝓝 (d a b))) → S Y d
  exists_uniform_distance_coefficient : ∀ {Y d}, S Y d → ∀ a c b b' e e', ∃ K : ℝ, ∀ m v : ℕ, v ≤ m → ∃ l : ℝ,
    l * d a c + m * d b e ≤ K + max (l * (d a b + d b b' + d b' c) + m * d b' e + (v + 1) * d b b')
      (l * (d a e + d e e' + d e' c) + m * d b e' - v * d e e')
  sat : ∀ {Y d}, S Y d → ∃ (Z : Type) (d' : Z → Z → ℝ) (i : Y → Z) (m : Y → Y → ℝ → Z), S Z d' ∧
    (∀ u v, d' (i u) (i v) = d u v) ∧ (∀ x y, ∀ r ∈ Icc (0:ℝ) 1, is_metric_interpolant d' (i x) (i y) r (m x y r)) ∧
    (∀ x y, ∀ r ∈ Icc (0:ℝ) 1, ∀ r' ∈ Icc (0:ℝ) 1, d' (m x y r) (m x y r') ≤ |r - r'| * d x y) ∧
    ∀ x y x' y', ∀ r ∈ Icc (0:ℝ) 1, d' (m x y r) (m x' y' r) ≤ (1 - r) * d x x' + r * d y y'

variable {S : ∀ Y : Type, (Y → Y → ℝ) → Prop} (I : PseudometricClassLaws S) {Y : Type} {d : Y → Y → ℝ}
include I

lemma PseudometricClassLaws.o153732 (h : S Y d) (x y) : 0 ≤ d x y := by
  have := I.exi_200 h x y x
  rw [I.self h, I.comm h y x] at this
  linarith

lemma PseudometricClassLaws.twm_100 (h : S Y d) {a c b b' e e'} (h1 : d a b + d b b' + d b' c = d a c)
    (h2 : d a e + d e e' + d e' c = d a c) (h3 : d b b' = d e e') :
    2 * d b e ≤ d b' e + d b e' := by
  wlog hl : d b' e ≤ d b e' generalizing b b' e e'
  · have := this h2 h1 h3.symm (by rw [I.comm h e' b, I.comm h e b']; linarith)
    rw [I.comm h e b, I.comm h e' b, I.comm h e b'] at this
    linarith
  have t1 := I.exi_200 h b b' e
  have t2 := I.exi_200 h b e' e
  have matrix_submodule_bound_combined := I.exi_200 h b b' e'
  have integral_base_of_positive_level := I.exi_200 h b' e e'
  rw [I.comm h e' e, ← h3] at t2
  rw [← h3] at integral_base_of_positive_level
  rcases (I.o153732 h b b').eq_or_lt with h0 | hδ
  · rw [← h0] at t1 t2
    linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ * (2 * d b b') = d b e' - d b' e := ⟨_, div_mul_cancel₀ _ (by positivity)⟩
  have h_ne_zero_1249 : 0 ≤ θ := by nlinarith
  have h_le_5931 : θ ≤ 1 := by nlinarith
  obtain ⟨K, hK⟩ := I.exists_uniform_distance_coefficient h a c b b' e e'
  have key : ∀ m : ℕ, (m : ℝ) * d b e ≤ K + d b b' + m * ((d b' e + d b e') / 2) := by
    intro m
    have hv1 : (⌊θ * m⌋₊ : ℝ) ≤ θ * m := Nat.floor_le (by positivity)
    have polynomial_span_condition_holds := Nat.lt_floor_add_one (θ * m)
    obtain ⟨l, hl'⟩ :=
      hK m ⌊θ * m⌋₊ (Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) h_le_5931))
    rw [h1, h2, ← h3] at hl'
    have p1 := mul_le_mul_of_nonneg_right hv1 hδ.le
    have p2 := mul_le_mul_of_nonneg_right polynomial_span_condition_holds.le hδ.le
    have projection_eq_of_bracket_eq_zero : θ * m * d b b' = m * (d b e' - d b' e) / 2 := by linear_combination (m : ℝ) / 2 * hθ
    rcases le_max_iff.1 (sub_le_iff_le_add'.2 hl') with H | H <;> linarith
  by_contra hc
  obtain ⟨m, hm⟩ := exists_nat_gt ((K + d b b') / (d b e - (d b' e + d b e') / 2))
  rw [div_lt_iff₀ (by linarith)] at hm
  linarith [key m]

lemma PseudometricClassLaws.lift_unique_of_jacobian (h : S Y d) {x y r c c'} (h1 : is_metric_interpolant d x y r c)
    (h2 : is_metric_interpolant d x y r c') : d c c' = 0 := by
  obtain ⟨Z, D, i, m, int_109, hi, hm, hl, -⟩ := I.sat h
  have hD := I.o153732 int_109
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 - r) * d x y := ⟨_, rfl⟩
  have bound : ∀ M : ℕ, 0 < M → d c c' ^ 2 * M ≤ 2 * ρ ^ 2 := by
    intro M hM
    have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
    obtain ⟨q, hq⟩ : ∃ q, q = ρ / M := ⟨_, rfl⟩
    have hMq : M * q = ρ := by rw [hq]; field_simp
    have key : ∀ c, is_metric_interpolant d x y r c → ∀ j : ℕ, j ≤ M → D (i y) (m y c (j / M)) = j * q ∧
        D (i x) (m y c (j / M)) = d x y - j * q ∧ D (m y c (j / M)) (i c) = ρ - j * q := by
      intro c hc j hj
      obtain ⟨e1, e2⟩ :=
        hm y c (j / M) ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hM'.le⟩
      rw [hi, I.comm h y c, hc.2, ← hρ] at e1 e2
      have t := I.exi_200 int_109 (i x) (i c) (m y c (j / M))
      have t' := I.exi_200 int_109 (i x) (m y c (j / M)) (i y)
      rw [hi, hc.1, I.comm int_109 (i c)] at t
      rw [hi, I.comm int_109 _ (i y)] at t'
      have : (j : ℝ) / M * ρ = j * q := by rw [hq]; ring
      refine ⟨by rw [e1, this], le_antisymm (by linarith) (by linarith), by rw [e2]; linarith⟩
    have step : ∀ c, is_metric_interpolant d x y r c → ∀ j : ℕ, j + 1 ≤ M →
        D (m y c ((j + 1 : ℕ) / M)) (m y c (j / M)) = q := by
      intro c hc j hj
      have a1 := (key c hc (j + 1) hj).1
      have a0 := (key c hc j (by omega)).1
      have t := I.exi_200 int_109 (i y) (m y c (j / M)) (m y c ((j + 1 : ℕ) / M))
      have u := hl y c (((j + 1 : ℕ) : ℝ) / M)
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hM'.le⟩ (j / M)
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (by omega : j ≤ M)) hM'.le⟩
      rw [I.comm h y c, hc.2, ← hρ, show ((j + 1 : ℕ) : ℝ) / M - j / M = 1 / M by push_cast; ring,
        abs_of_pos (by positivity)] at u
      rw [I.comm int_109 (m y c (j / M))] at t
      have : 1 / (M : ℝ) * ρ = q := by rw [hq]; ring
      push_cast at a1 t u ⊢
      exact le_antisymm (by linarith) (by linarith)
    have edge : ∀ a b : ℕ, a ≤ M → b ≤ M → a = 0 ∨ b = 0 →
        D (m y c (a / M)) (m y c' (b / M)) ^ 2 ≤ q ^ 2 * (((a : ℝ) - b) ^ 2 + a + b) := by
      intro a b ha hb h0
      have mem_level_three_of_related := (key c h1 a ha).1
      have t := I.exi_200 int_109 (m y c (a / M)) (i y) (m y c' (b / M))
      rw [I.comm int_109 _ (i y), mem_level_three_of_related, (key c' h2 b hb).1] at t
      have h0 : (a : ℝ) * b * q ^ 2 = 0 := by rcases h0 with rfl | rfl <;> simp
      nlinarith [pow_le_pow_left₀ (hD _ _) t 2, hD (i y) (m y c (a / M)),
        mul_nonneg (sq_nonneg q) (add_nonneg a.cast_nonneg b.cast_nonneg)]
    have chain : ∀ n a b : ℕ, a + b ≤ n → a ≤ M → b ≤ M →
        D (m y c (a / M)) (m y c' (b / M)) ^ 2 ≤ q ^ 2 * (((a : ℝ) - b) ^ 2 + a + b) := by
      intro n
      induction n with
      | zero => exact fun a b hab ha hb => edge a b ha hb (by omega)
      | succ n ih =>
        intro a b hab ha hb
        by_cases h0 : a = 0 ∨ b = 0
        · exact edge a b ha hb h0
        obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        have f1 := ih a (b + 1) (by omega) (by omega) hb
        have f2 := ih (a + 1) b (by omega) ha (by omega)
        obtain ⟨h_arg_11930, h_le_2217, -⟩ := key c h1 (a + 1) ha
        obtain ⟨h_arg_5954, h_arg_4846, -⟩ := key c h1 a (by omega)
        obtain ⟨h_arg_11450, h_arg_12979, -⟩ := key c' h2 (b + 1) hb
        obtain ⟨h_arg_2606, h_arg_8101, -⟩ := key c' h2 b (by omega)
        have uniform_bound_self_adjoint_integral_matrix := step c h1 a ha
        have exists_subst_hom_preserving_constant := step c' h2 b hb
        have w := I.twm_100 int_109 (a := i x) (c := i y) (h1 := by
          rw [h_le_2217, uniform_bound_self_adjoint_integral_matrix, I.comm int_109 (m y c (a / M)) (i y), h_arg_5954, hi]; push_cast; ring) (h2 := by
          rw [h_arg_12979, exists_subst_hom_preserving_constant, I.comm int_109 (m y c' (b / M)) (i y), h_arg_2606, hi]; push_cast; ring)
          (uniform_bound_self_adjoint_integral_matrix.trans exists_subst_hom_preserving_constant.symm)
        have hle : D (m y c ((a + 1 : ℕ) / M)) (m y c' ((b + 1 : ℕ) / M)) ≤
            (D (m y c (a / M)) (m y c' ((b + 1 : ℕ) / M)) +
              D (m y c ((a + 1 : ℕ) / M)) (m y c' (b / M))) / 2 := by linarith
        have := pow_le_pow_left₀ (hD _ _) hle 2
        push_cast at f1 f2 this ⊢
        nlinarith [sq_nonneg (D (m y c (a / M)) (m y c' (((b : ℝ) + 1) / M)) -
          D (m y c (((a : ℝ) + 1) / M)) (m y c' (b / M)))]
    have e := chain (M + M) M M le_rfl le_rfl le_rfl
    have dot_product_ad_eq := (key c h1 M le_rfl).2.2
    have h_loc_8051 := (key c' h2 M le_rfl).2.2
    rw [hMq, sub_self] at dot_product_ad_eq h_loc_8051
    have t := I.exi_200 int_109 (i c) (m y c (M / M)) (i c')
    have t' := I.exi_200 int_109 (m y c (M / M)) (m y c' (M / M)) (i c')
    rw [hi, I.comm int_109 (i c), dot_product_ad_eq, zero_add] at t
    rw [h_loc_8051, add_zero] at t'
    have := pow_le_pow_left₀ (I.o153732 h c c') (t.trans t') 2
    rw [← hMq]
    nlinarith [mul_le_mul_of_nonneg_right (this.trans e) hM'.le]
  by_contra eva_108
  have hpos : 0 < d c c' ^ 2 := pow_pos (lt_of_le_of_ne (I.o153732 h c c') (Ne.symm eva_108)) 2
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * ρ ^ 2 / d c c' ^ 2)
  have first_period_eq : 0 < M := Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) hM)
  rw [div_lt_iff₀ hpos] at hM
  linarith [bound M first_period_eq]

lemma PseudometricClassLaws.conv (h : S Y d) {x y x' y' r c c'} (hr : r ∈ Icc (0:ℝ) 1) (h1 : is_metric_interpolant d x y r c)
    (h2 : is_metric_interpolant d x' y' r c') : d c c' ≤ (1 - r) * d x x' + r * d y y' := by
  obtain ⟨Z, D, i, m, int_109, hi, hm, -, hc⟩ := I.sat h
  have tr : ∀ {a b c}, is_metric_interpolant d a b r c → D (i c) (m a b r) = 0 := fun hd =>
    I.lift_unique_of_jacobian int_109 (by unfold is_metric_interpolant; rw [hi, hi, hi]; exact hd) (hm _ _ r hr)
  have t1 := I.exi_200 int_109 (i c) (m x y r) (i c')
  have t2 := I.exi_200 int_109 (m x y r) (m x' y' r) (i c')
  rw [hi, tr h1] at t1
  rw [I.comm int_109 (m x' y' r) (i c'), tr h2] at t2
  linarith [hc x y x' y' r hr]

lemma PseudometricClassLaws.metric_interpolant_self (h : S Y d) (x r) : is_metric_interpolant d x x r x := by
  simp [is_metric_interpolant, I.self h]

omit I in
lemma exists_pointwise_ultrafilter_limit {ι T : Type} (U : Ultrafilter ι) (f : ι → T → ℝ) (h : ∀ t, ∃ C, ∀ᶠ i in U, |f i t| ≤ C) :
    ∃ g : T → ℝ, ∀ t, Tendsto (fun i => f i t) U (𝓝 (g t)) := by
  choose C hC using h
  have : ∀ t, ∃ x, Tendsto (fun i => f i t) U (𝓝 x) := fun t => by
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C t) (b := C t)).ultrafilter_le_nhds
      (U.map fun i => f i t) (by
        rw [Ultrafilter.coe_map, le_principal_iff]
        exact (hC t).mono fun i hi => abs_le.1 hi)
    exact ⟨x, by rwa [Ultrafilter.coe_map] at hx⟩
  choose g hg using this
  exact ⟨g, hg⟩

end PadicComplexValuation.M

namespace PadicComplexValuation.M
open Filter Topology Set
variable {S : ∀ Y : Type, (Y → Y → ℝ) → Prop} (I : PseudometricClassLaws S) {Y : Type} {d : Y → Y → ℝ}

def TranslatedThresholdFamily (d : Y → Y → ℝ) (γ : ℝ → Y) : Prop :=
  ∀ s ∈ Icc (-1:ℝ) 2, ∀ t ∈ Icc (-1:ℝ) 2, d (γ s) (γ t) = |s - t|
def CharZeroCoordinateData (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) (L : ℝ → ℝ) : Prop :=
  ∃ (Y : Type) (d : Y → Y → ℝ) (A : Y) (γ : ℝ → Y), S Y d ∧ TranslatedThresholdFamily d γ ∧ ∀ s, L s = d (γ s) A
def NormalizedWeightCoordinates (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) (N : ℝ × ℝ → ℝ) : Prop :=
  S (ℝ × ℝ) (fun u v => N (u - v)) ∧ (∀ r : ℝ, 0 ≤ r → ∀ v, N (r • v) = r * N v) ∧ N (1, 0) = 1

lemma TranslatedThresholdFamily.hol_100 {γ} (h : TranslatedThresholdFamily d γ) {s t r u} (hs : s ∈ Icc (-1:ℝ) 2) (ht : t ∈ Icc (-1:ℝ) 2)
    (hr : r ∈ Icc (0:ℝ) 1)
    (hu : u = (1 - r) * s + r * t) : is_metric_interpolant d (γ s) (γ t) r (γ u) := by
  subst hu
  have hu : (1 - r) * s + r * t ∈ Icc (-1 : ℝ) 2 := by
    constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2, hr.1, hr.2]
  unfold is_metric_interpolant
  constructor
  · rw [h _ hs _ hu, h _ hs _ ht, show s - ((1 - r) * s + r * t) = r * (s - t) by ring, abs_mul,
      abs_of_nonneg hr.1]
  · rw [h _ hu _ ht, h _ hs _ ht, show (1 - r) * s + r * t - t = (1 - r) * (s - t) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hr.2)]
include I

lemma CharZeroCoordinateData.exists_eval_growth_lipschitz {L} (h : CharZeroCoordinateData S L) {s t} (hs : s ∈ Icc (-1:ℝ) 2) (ht : t ∈ Icc (-1:ℝ) 2) :
    L s ≤ L t + |s - t| := by
  obtain ⟨Y, d, A, γ, hY, hγ, hL⟩ := h
  rw [hL, hL, ← hγ s hs t ht, add_comm]
  exact I.exi_200 hY _ _ _
lemma CharZeroCoordinateData.maps_ball_of_dense_sphere {L} (h : CharZeroCoordinateData S L) : ConvexOn ℝ (Icc (-1) 2) L := by
  refine ⟨convex_Icc _ _, fun s hs t ht a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  obtain ⟨Y, d, A, γ, hY, hγ, hL⟩ := h
  simp only [smul_eq_mul, hL]
  exact I.conv hY ⟨hb, by linarith⟩ (hγ.hol_100 hs ht ⟨hb, by linarith⟩ rfl) (I.metric_interpolant_self hY A b)

lemma CharZeroCoordinateData.derivation_complexity_bound {L} (h : CharZeroCoordinateData S L) : ∃ β, ∀ s, 0 ≤ s →
    Tendsto (fun e => (L (e * s) - L 0) / e) (𝓝[>] 0) (𝓝 (β * s)) := by
  have hd := (CharZeroCoordinateData.maps_ball_of_dense_sphere I h).hasDerivWithinAt_rightDeriv_of_mem_interior (x := 0)
    (by rw [interior_Icc]; norm_num)
  replace hd := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi (0 : ℝ))).1 hd
  refine ⟨derivWithin L (Ioi 0) 0, fun s hs => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simpa using tendsto_const_nhds
  have h0 := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
    Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0)).mul_const s
  rw [zero_mul] at h0
  have hm : Tendsto (fun e : ℝ => e * s) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
      (by filter_upwards [self_mem_nhdsWithin] with e he using mul_pos he hs)
  refine ((hd.comp hm).mul_const s).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have : e ≠ 0 := ne_of_gt he
  have : s ≠ 0 := ne_of_gt hs
  simp only [Function.comp_apply, slope_def_field, sub_zero]
  field_simp

lemma PseudometricClassLaws.exists_nested_interpolation_family (h : S Y d) (n : ℕ) : ∃ (Z : Type) (e : Z → Z → ℝ) (i : Y → Z) (P : ℕ → Z → Prop),
    S Z e ∧
    (∀ u v, e (i u) (i v) = d u v) ∧ (∀ k x, P k (i x)) ∧ (∀ k x, P k x → P (k + 1) x) ∧
    ∀ k < n, ∀ x y r, P k x → P k y → r ∈ Icc (0:ℝ) 1 → ∃ c, P (k + 1) c ∧ is_metric_interpolant e x y r c := by
  induction n with
  | zero => exact ⟨Y, d, id, fun _ _ => True, h, fun _ _ => rfl, fun _ _ => trivial,
      fun _ _ _ => trivial, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    obtain ⟨Z, e, i, P, int_109, hi, h0, hP, hk⟩ := ih
    obtain ⟨W, e', j, m, hW, hj, hm, -⟩ := I.sat int_109
    refine ⟨W, e', j ∘ i, fun k z => k ≤ n → ∃ x, P k x ∧ j x = z, hW,
      fun u v => by simp only [Function.comp_apply, hj, hi], fun k x _ => ⟨_, h0 k x, rfl⟩,
      fun k z hz hk' => ?_, fun k hk' x y r hx hy hr => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hz (by omega)
      exact ⟨x, hP k x hx, rfl⟩
    · obtain ⟨x0, hx0, rfl⟩ := hx (by omega)
      obtain ⟨frame_residual, hy0, rfl⟩ := hy (by omega)
      rcases Nat.lt_or_ge k n with hlt | has_independent_restrictions
      · obtain ⟨c, hc, hd⟩ := hk k hlt x0 frame_residual r hx0 hy0 hr
        refine ⟨j c, fun _ => ⟨c, hc, rfl⟩, ?_⟩
        unfold is_metric_interpolant at hd ⊢
        rw [hj, hj, hj]
        exact hd
      · exact ⟨m x0 frame_residual r, fun h' => absurd h' (by omega), hm x0 frame_residual r hr⟩

def has_normalized_inverse_data (d : Y → Y → ℝ) (o : Y) (z : ℝ → Y) : Prop := ∃ C, ∀ᶠ e in 𝓝[>] (0:ℝ), d o (z e) ≤ e * C

lemma has_normalized_inverse_data.reindex_bounded_family (h : S Y d) {o z z'} (hz : has_normalized_inverse_data d o z) {g : ℝ → ℝ} {c} (hg : Tendsto g (𝓝[>] 0) (𝓝 c))
    (H : ∀ᶠ e in 𝓝[>] (0:ℝ), d (z e) (z' e) ≤ e * g e) : has_normalized_inverse_data d o z' := by
  obtain ⟨C, hC⟩ := hz
  refine ⟨C + (c + 1), ?_⟩
  filter_upwards [hC, H, hg.eventually (gt_mem_nhds (lt_add_one c)), self_mem_nhdsWithin]
    with e h1 h2 h3 h4
  have h4 : 0 < e := h4
  linarith [I.exi_200 h o (z e) (z' e), mul_le_mul_of_nonneg_left h3.le h4.le]

lemma PseudometricClassLaws.con_100 (h : S Y d) (o : Y) : ∃ w : {z // has_normalized_inverse_data d o z} → {z // has_normalized_inverse_data d o z} → ℝ, S _ w ∧
    (∀ z z' (g : ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) →
      (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) ≤ e * g e) → w z z' ≤ c) ∧
    (∀ z z' (g : ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) →
      (∀ᶠ e in 𝓝[>] (0:ℝ), e * g e ≤ d (z.1 e) (z'.1 e)) → c ≤ w z z') ∧
    ∀ z z' y y', (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) ≤ d (y.1 e) (y'.1 e)) → w z z' ≤ w y y' ∧
      ∀ r, (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) = r * d (y.1 e) (y'.1 e)) →
        w z z' = r * w y y' := by
  let U := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have hU : (U : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hpos : ∀ᶠ e in (U : Filter ℝ), 0 < e := hU self_mem_nhdsWithin
  obtain ⟨g, hg⟩ := exists_pointwise_ultrafilter_limit U (fun e (p : {z // has_normalized_inverse_data d o z} × {z // has_normalized_inverse_data d o z}) =>
    e⁻¹ * d (p.1.1 e) (p.2.1 e)) (by
      rintro ⟨⟨z, C, hC⟩, ⟨z', C', hC'⟩⟩
      refine ⟨C + C', hU ?_⟩
      filter_upwards [hC, hC', self_mem_nhdsWithin] with e h1 h2 h3
      have h3 : 0 < e := h3
      have := I.exi_200 h (z e) o (z' e)
      rw [I.comm h (z e) o] at this
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 h3.le) (I.o153732 h _ _)), inv_mul_le_iff₀ h3]
      linarith)
  refine ⟨fun z z' => g (z, z'), ?_, fun z z' g' c hg' H => ?_, fun z z' g' c hg' H => ?_,
    fun z z' y y' H => ⟨?_, fun r H' => ?_⟩⟩
  · refine I.lim (U : Filter ℝ) (fun e => if 0 < e then fun a b => e⁻¹ * d (a.1 e) (b.1 e)
      else fun a b => d (a.1 e) (b.1 e)) (fun e => ?_) (fun a b => (hg (a, b)).congr' ?_)
    · split_ifs with he
      · exact I.scale (I.pull h fun a : {z // has_normalized_inverse_data d o z} => a.1 e) _ (inv_pos.2 he)
      · exact I.pull h fun a : {z // has_normalized_inverse_data d o z} => a.1 e
    · filter_upwards [hpos] with e he
      simp [he]
  · refine le_of_tendsto_of_tendsto (hg (z, z')) (hg'.mono_left hU) ?_
    filter_upwards [hU H, hpos] with e h1 h2
    rw [inv_mul_le_iff₀ h2]
    exact h1
  · refine le_of_tendsto_of_tendsto (hg'.mono_left hU) (hg (z, z')) ?_
    filter_upwards [hU H, hpos] with e h1 h2
    rw [le_inv_mul_iff₀ h2]
    exact h1
  · refine le_of_tendsto_of_tendsto (hg (z, z')) (hg (y, y')) ?_
    filter_upwards [hU H, hpos] with e h1 h2
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h2.le)
  · refine tendsto_nhds_unique_of_eventuallyEq (hg (z, z')) ((hg (y, y')).const_mul r) ?_
    filter_upwards [hU H'] with e h1
    simp only [h1]
    ring

lemma CharZeroCoordinateData.exists_hermitian_quadratic_potential {L} (hL : CharZeroCoordinateData S L) : ∃ w : ℝ × ℝ → ℝ × ℝ → ℝ, S _ w ∧
    (∀ x y, 0 ≤ x → 0 ≤ y → ∀ r ∈ Icc (0:ℝ) 1, is_metric_interpolant w x y r ((1 - r) • x + r • y)) ∧
    (∀ s t t', 0 ≤ s → 0 ≤ t → t ≤ t' → w (s, t) (s, t') = (t' - t) * L 0) ∧
    (∀ s s' t, 0 ≤ s → 0 ≤ s' → 0 ≤ t → w (s, t) (s', t) ≤ |s - s'|) ∧
    (∀ s s', 0 ≤ s → 0 ≤ s' → |s - s'| ≤ w (s, 0) (s', 0)) ∧
    ∀ a ∈ Ico (-1:ℝ) 2, w (1 + a, 0) (1, 1) ≤ L a := by
  obtain ⟨β, hβ⟩ := CharZeroCoordinateData.derivation_complexity_bound I hL
  have exists_eval_growth_lipschitz : ∀ {s t : ℝ}, s ∈ Icc (-1 : ℝ) 2 → t ∈ Icc (-1 : ℝ) 2 → L s ≤ L t + |s - t| :=
    CharZeroCoordinateData.exists_eval_growth_lipschitz I hL
  obtain ⟨Y, d, A, γ, hY, hγ, h_loc_13903⟩ := hL
  obtain ⟨Z, D, i, P, int_109, hi, hP0, hPs, hk⟩ := I.exists_nested_interpolation_family hY 3
  haveI : Nonempty Z := ⟨i A⟩
  choose! m h_loc_19757 h_le_3673 using hk
  have hD := I.o153732 int_109
  have hDA : ∀ s, D (i (γ s)) (i A) = L s := fun s => by rw [hi, h_loc_13903]
  have h_loc_5300 : ∀ s t, s ∈ Icc (-1 : ℝ) 2 → t ∈ Icc (-1 : ℝ) 2 → D (i (γ s)) (i (γ t)) = |s - t| :=
    fun s t hs ht => by rw [hi, hγ s hs t ht]
  have h_loc_23444 : ∀ {s t r u}, s ∈ Icc (-1 : ℝ) 2 → t ∈ Icc (-1 : ℝ) 2 → r ∈ Icc (0 : ℝ) 1 →
      u = (1 - r) * s + r * t → is_metric_interpolant D (i (γ s)) (i (γ t)) r (i (γ u)) := fun hs ht hr hu => by
    have := hγ.hol_100 hs ht hr hu
    unfold is_metric_interpolant at this ⊢
    rwa [hi, hi, hi]
  have he0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have pos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  have cont_diff_at_smul_fderiv_apply : ∀ c : ℝ, ∀ᶠ e in 𝓝[>] (0 : ℝ), e * c ≤ 1 := fun c =>
    (he0.mul_const c).eventually (ge_mem_nhds (by simp))
  have hLc : ∀ s, 0 ≤ s → Tendsto (fun e => L (e * s)) (𝓝[>] 0) (𝓝 (L 0)) := fun s hs => by
    have := ((hβ s hs).mul he0).const_add (L 0)
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [pos] with e he
    rw [div_mul_cancel₀ _ he.ne']
    ring
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ → Z, ∀ s t e, G s t e = m 0 (i (γ (e * s))) (i A) (e * t) :=
    ⟨_, fun _ _ _ => rfl⟩
  have invariant_eq_prod_one_sub_sq : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ᶠ e in 𝓝[>] (0 : ℝ), P 1 (G s t e) ∧
      is_metric_interpolant D (i (γ (e * s))) (i A) (e * t) (G s t e) ∧
      D (i (γ (e * s))) (G s t e) = e * t * L (e * s) ∧
      D (G s t e) (i A) = (1 - e * t) * L (e * s) := fun s t hs ht => by
    filter_upwards [pos, cont_diff_at_smul_fderiv_apply t] with e he exists_unique_adic_variable_lift
    have hr : e * t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, exists_unique_adic_variable_lift⟩
    have hd := h_le_3673 0 (by norm_num) _ _ _ (hP0 0 (γ (e * s))) (hP0 0 A) hr
    rw [← hG] at hd
    exact ⟨by rw [hG]; exact h_loc_19757 0 (by norm_num) _ _ _ (hP0 0 _) (hP0 0 A) hr, hd,
      by rw [hd.1, hDA], by rw [hd.2, hDA]⟩
  have h_le_421 : ∀ s, 0 ≤ s → has_normalized_inverse_data D (i (γ 0)) fun e => i (γ (e * s)) := fun s hs => ⟨s, by
    filter_upwards [pos, cont_diff_at_smul_fderiv_apply s] with e he eval_sum_smul_basis
    rw [h_loc_5300 _ _ (by norm_num) ⟨by nlinarith, by linarith⟩, zero_sub, abs_neg,
      abs_of_nonneg (by positivity)]⟩
  have h_loc_1919 : ∀ s t, 0 ≤ s → 0 ≤ t → has_normalized_inverse_data D (i (γ 0)) (G s t) := fun s t hs ht =>
    has_normalized_inverse_data.reindex_bounded_family I int_109 (h_le_421 s hs) ((hLc s hs).const_mul t) (by
      filter_upwards [invariant_eq_prod_one_sub_sq s t hs ht] with e h
      rw [h.2.2.1, mul_assoc])
  obtain ⟨w, hw, height_linear_forms_le, hlo, hmono⟩ := I.con_100 int_109 (i (γ 0))
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ → {z // has_normalized_inverse_data D (i (γ 0)) z}, ∀ s t, 0 ≤ s → 0 ≤ t →
      (Φ (s, t)).1 = G s t :=
    ⟨fun p => ⟨_, h_loc_1919 (max p.1 0) (max p.2 0) (le_max_right _ _) (le_max_right _ _)⟩,
      fun s t hs ht => by simp only [max_eq_left hs, max_eq_left ht]⟩
  have mid : ∀ s t : ℝ, ∀ hs : 0 ≤ s, 0 ≤ t → ∀ (z : {z // has_normalized_inverse_data D (i (γ 0)) z}) (g1 g2 : ℝ → ℝ),
      Tendsto g1 (𝓝[>] 0) (𝓝 (t * L 0)) → Tendsto g2 (𝓝[>] 0) (𝓝 (t * L 0)) →
      (∀ᶠ e in 𝓝[>] (0 : ℝ), P 2 (z.1 e) ∧ D (i (γ (e * s))) (z.1 e) ≤ e * g1 e ∧
        D (z.1 e) (i A) ≤ L (e * s) - e * g2 e) →
      ∃ y : {z // has_normalized_inverse_data D (i (γ 0)) z}, (∀ᶠ e in 𝓝[>] (0 : ℝ), y.1 e = m 2 (z.1 e) (i A) (e * t)) ∧
        is_metric_interpolant w ⟨_, h_le_421 s hs⟩ y (1 / 2) z := by
    intro s t hs ht z g1 g2 hg1 hg2 H
    have l1 : Tendsto (fun e => L (e * s) - e * g1 e) (𝓝[>] 0) (𝓝 (L 0)) := by
      simpa using (hLc s hs).sub (he0.mul hg1)
    have exists_square_decomposition_of_quartic : Tendsto (fun e => L (e * s) - e * g2 e) (𝓝[>] 0) (𝓝 (L 0)) := by
      simpa using (hLc s hs).sub (he0.mul hg2)
    have E : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e * t ≤ 1 ∧ D (i (γ (e * s))) (z.1 e) ≤ e * g1 e ∧
        D (z.1 e) (i A) ≤ L (e * s) - e * g2 e ∧
        D (z.1 e) (m 2 (z.1 e) (i A) (e * t)) = e * t * D (z.1 e) (i A) ∧
        D (m 2 (z.1 e) (i A) (e * t)) (i A) = (1 - e * t) * D (z.1 e) (i A) := by
      filter_upwards [H, pos, cont_diff_at_smul_fderiv_apply t] with e h he exists_unique_adic_variable_lift
      obtain ⟨d1, d2⟩ := h_le_3673 2 (by norm_num) (z.1 e) (i A) (e * t) h.1 (hP0 2 A) ⟨by positivity, exists_unique_adic_variable_lift⟩
      exact ⟨he, exists_unique_adic_variable_lift, h.2.1, h.2.2, d1, d2⟩
    have hy : has_normalized_inverse_data D (i (γ 0)) fun e => m 2 (z.1 e) (i A) (e * t) :=
      has_normalized_inverse_data.reindex_bounded_family I int_109 z.2 (exists_square_decomposition_of_quartic.const_mul t) (E.mono fun e h => by
        rw [h.2.2.2.2.1]
        linarith [mul_le_mul_of_nonneg_left h.2.2.2.1 (mul_nonneg h.1.le ht)])
    refine ⟨⟨_, hy⟩, Eventually.of_forall fun e => rfl, ?_⟩
    have tez_100 := height_linear_forms_le ⟨_, h_le_421 s hs⟩ z g1 _ hg1 (E.mono fun e h => h.2.2.1)
    have h_loc_14471 := hlo ⟨_, h_le_421 s hs⟩ z g2 _ hg2 (E.mono fun e h => by
      dsimp only
      have := I.exi_200 int_109 (i (γ (e * s))) (z.1 e) (i A)
      rw [hDA] at this
      linarith [h.2.2.2.1])
    have twm_100 := height_linear_forms_le z ⟨_, hy⟩ _ _ (exists_square_decomposition_of_quartic.const_mul t) (E.mono fun e h => by
      dsimp only
      rw [h.2.2.2.2.1]
      linarith [mul_le_mul_of_nonneg_left h.2.2.2.1 (mul_nonneg h.1.le ht)])
    have h_le_6198 := hlo z ⟨_, hy⟩ _ _ (l1.const_mul t) (E.mono fun e h => by
      dsimp only
      have := I.exi_200 int_109 (i (γ (e * s))) (z.1 e) (i A)
      rw [hDA] at this
      rw [h.2.2.2.2.1]
      linarith [mul_le_mul_of_nonneg_left (show L (e * s) - e * g1 e ≤ D (z.1 e) (i A) by
        linarith [h.2.2.1]) (mul_nonneg h.1.le ht)])
    have analytic_tensor_entry := hlo ⟨_, h_le_421 s hs⟩ ⟨_, hy⟩ _ _
      (((hLc s hs).const_mul t).add (((he0.mul_const t).const_sub 1).mul hg2)) (E.mono fun e h => by
        dsimp only
        have := I.exi_200 int_109 (i (γ (e * s))) (m 2 (z.1 e) (i A) (e * t)) (i A)
        rw [hDA, h.2.2.2.2.2] at this
        linarith [mul_le_mul_of_nonneg_left h.2.2.2.1 (show 0 ≤ 1 - e * t by linarith [h.2.1])])
    have tr := I.exi_200 hw ⟨_, h_le_421 s hs⟩ z ⟨_, hy⟩
    unfold is_metric_interpolant
    constructor <;> linarith
  have vanishing_of_homogeneous_saturation : ∀ x y : ℝ × ℝ, 0 ≤ x → 0 ≤ y → ∀ r ∈ Icc (0 : ℝ) 1,
      is_metric_interpolant (fun x y => w (Φ x) (Φ y)) x y r ((1 - r) • x + r • y) := by
    rintro ⟨x1, deformed_anticommutator⟩ ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ r hr
    replace hx1 : 0 ≤ x1 := hx1
    replace hx2 : 0 ≤ deformed_anticommutator := hx2
    replace hy1 : 0 ≤ mixed_anticommutator_eq_scaled_delta := hy1
    replace hy2 : 0 ≤ y2 := hy2
    obtain ⟨v1, hv1⟩ : ∃ v, v = (1 - r) * x1 + r * mixed_anticommutator_eq_scaled_delta := ⟨_, rfl⟩
    obtain ⟨v2, polynomial_span_condition_holds⟩ : ∃ v, v = (1 - r) * deformed_anticommutator + r * y2 := ⟨_, rfl⟩
    rw [show (1 - r) • ((x1, deformed_anticommutator) : ℝ × ℝ) + r • (mixed_anticommutator_eq_scaled_delta, y2) = (v1, v2) from
      Prod.ext (by simp [hv1]) (by simp [polynomial_span_condition_holds])]
    have h_loc_20117 : 0 ≤ v1 := by rw [hv1]; nlinarith [hr.1, hr.2]
    have h_mem_522 : 0 ≤ v2 := by rw [polynomial_span_condition_holds]; nlinarith [hr.1, hr.2]
    have hg1 : Tendsto (fun e => (1 - r) * (deformed_anticommutator * L (e * x1)) + r * (y2 * L (e * mixed_anticommutator_eq_scaled_delta))) (𝓝[>] 0)
        (𝓝 (v2 * L 0)) := by
      convert (((hLc x1 hx1).const_mul deformed_anticommutator).const_mul (1 - r)).add
        (((hLc mixed_anticommutator_eq_scaled_delta hy1).const_mul y2).const_mul r) using 2
      rw [polynomial_span_condition_holds]; ring
    have hg2 : Tendsto (fun e => (L (e * v1) - L 0) / e - (1 - r) * ((L (e * x1) - L 0) / e) -
        r * ((L (e * mixed_anticommutator_eq_scaled_delta) - L 0) / e) + ((1 - r) * (deformed_anticommutator * L (e * x1)) + r * (y2 * L (e * mixed_anticommutator_eq_scaled_delta))))
        (𝓝[>] 0) (𝓝 (v2 * L 0)) := by
      convert (((hβ v1 h_loc_20117).sub ((hβ x1 hx1).const_mul (1 - r))).sub
        ((hβ mixed_anticommutator_eq_scaled_delta hy1).const_mul r)).add hg1 using 2
      rw [hv1]; ring
    obtain ⟨u, hu⟩ : ∃ u : ℝ → Z, ∀ e, u e = m 1 (G x1 deformed_anticommutator e) (G mixed_anticommutator_eq_scaled_delta y2 e) r := ⟨_, fun _ => rfl⟩
    have constraint_indicator_product : ∀ᶠ e in 𝓝[>] (0 : ℝ), P 2 (u e) ∧ is_metric_interpolant D (G x1 deformed_anticommutator e) (G mixed_anticommutator_eq_scaled_delta y2 e) r (u e) ∧
        D (i (γ (e * v1))) (u e) ≤ e * ((1 - r) * (deformed_anticommutator * L (e * x1)) + r * (y2 * L (e * mixed_anticommutator_eq_scaled_delta))) ∧
        D (u e) (i A) ≤ L (e * v1) - e * ((L (e * v1) - L 0) / e -
          (1 - r) * ((L (e * x1) - L 0) / e) - r * ((L (e * mixed_anticommutator_eq_scaled_delta) - L 0) / e) +
            ((1 - r) * (deformed_anticommutator * L (e * x1)) + r * (y2 * L (e * mixed_anticommutator_eq_scaled_delta)))) := by
      filter_upwards [invariant_eq_prod_one_sub_sq x1 deformed_anticommutator hx1 hx2, invariant_eq_prod_one_sub_sq mixed_anticommutator_eq_scaled_delta y2 hy1 hy2, pos, cont_diff_at_smul_fderiv_apply x1, cont_diff_at_smul_fderiv_apply mixed_anticommutator_eq_scaled_delta] with e exists_uniform_factorial_threshold gy he ex specialize_coefficients
      have du := h_le_3673 1 (by norm_num) _ _ r exists_uniform_factorial_threshold.1 gy.1 hr
      rw [← hu] at du
      have c1 := I.conv int_109 hr (h_loc_23444 (s := e * x1) (t := e * mixed_anticommutator_eq_scaled_delta) (u := e * v1)
        ⟨by nlinarith, by linarith⟩ ⟨by nlinarith, by linarith⟩ hr (by rw [hv1]; ring)) du
      have c2 := I.conv int_109 hr du (I.metric_interpolant_self int_109 (i A) r)
      rw [exists_uniform_factorial_threshold.2.2.1, gy.2.2.1] at c1
      rw [exists_uniform_factorial_threshold.2.2.2, gy.2.2.2] at c2
      refine ⟨by rw [hu]; exact h_loc_19757 1 (by norm_num) _ _ r exists_uniform_factorial_threshold.1 gy.1 hr, du, c1.trans_eq (by ring),
        c2.trans_eq ?_⟩
      linear_combination div_mul_cancel₀ (L (e * v1) - L 0) he.ne' -
        (1 - r) * div_mul_cancel₀ (L (e * x1) - L 0) he.ne' -
          r * div_mul_cancel₀ (L (e * mixed_anticommutator_eq_scaled_delta) - L 0) he.ne'
    have valuation_polynomial_data : has_normalized_inverse_data D (i (γ 0)) u := has_normalized_inverse_data.reindex_bounded_family I int_109 (h_le_421 v1 h_loc_20117) hg1 (constraint_indicator_product.mono fun e h => h.2.2.1)
    obtain ⟨AnalyticPolynomials_1, h_le_6454, exists_normalized_moment_derivative⟩ := mid v1 v2 h_loc_20117 h_mem_522 ⟨u, valuation_polynomial_data⟩ _ _ hg1 hg2
      (constraint_indicator_product.mono fun e h => ⟨h.1, h.2.2.1, h.2.2.2⟩)
    obtain ⟨DedekindArithmetic_10, h_le_5311, has_deriv_at_linear_mul_difference⟩ := mid v1 v2 h_loc_20117 h_mem_522 (Φ (v1, v2)) _ _ ((hLc v1 h_loc_20117).const_mul v2)
      ((hLc v1 h_loc_20117).const_mul v2) (by
        filter_upwards [invariant_eq_prod_one_sub_sq v1 v2 h_loc_20117 h_mem_522] with e h
        rw [hΦ v1 v2 h_loc_20117 h_mem_522]
        exact ⟨hPs 1 _ h.1, h.2.2.1.trans_le (le_of_eq (by ring)),
          h.2.2.2.trans_le (le_of_eq (by ring))⟩)
    have hm1 := (hmono AnalyticPolynomials_1 DedekindArithmetic_10 ⟨u, valuation_polynomial_data⟩ (Φ (v1, v2)) (by
      filter_upwards [h_le_6454, h_le_5311, constraint_indicator_product, invariant_eq_prod_one_sub_sq v1 v2 h_loc_20117 h_mem_522, pos, cont_diff_at_smul_fderiv_apply v2] with e h1 h2 h3 h4 he ev
      rw [h1, h2, hΦ v1 v2 h_loc_20117 h_mem_522]
      have hr : e * v2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, ev⟩
      have c := I.conv int_109 hr (h_le_3673 2 (by norm_num) _ (i A) _ h3.1 (hP0 2 A) hr)
        (h_le_3673 2 (by norm_num) _ (i A) _ (hPs 1 _ h4.1) (hP0 2 A) hr)
      rw [I.self int_109, mul_zero, add_zero] at c
      nlinarith [mul_nonneg hr.1 (hD (u e) (G v1 v2 e))])).1
    have z0 : w ⟨u, valuation_polynomial_data⟩ (Φ (v1, v2)) = 0 := by
      have hc := I.conv hw ⟨by norm_num, by norm_num⟩ exists_normalized_moment_derivative has_deriv_at_linear_mul_difference
      rw [I.self hw] at hc
      linarith [I.o153732 hw ⟨u, valuation_polynomial_data⟩ (Φ (v1, v2))]
    have a1 := (hmono (Φ (x1, deformed_anticommutator)) ⟨u, valuation_polynomial_data⟩ (Φ (x1, deformed_anticommutator)) (Φ (mixed_anticommutator_eq_scaled_delta, y2)) (by
      filter_upwards [constraint_indicator_product] with e h
      rw [hΦ x1 deformed_anticommutator hx1 hx2, hΦ mixed_anticommutator_eq_scaled_delta y2 hy1 hy2]
      exact h.2.1.1.trans_le (mul_le_of_le_one_left (hD _ _) hr.2))).2 r (by
        filter_upwards [constraint_indicator_product] with e h
        rw [hΦ x1 deformed_anticommutator hx1 hx2, hΦ mixed_anticommutator_eq_scaled_delta y2 hy1 hy2]
        exact h.2.1.1)
    have a2 := (hmono ⟨u, valuation_polynomial_data⟩ (Φ (mixed_anticommutator_eq_scaled_delta, y2)) (Φ (x1, deformed_anticommutator)) (Φ (mixed_anticommutator_eq_scaled_delta, y2)) (by
      filter_upwards [constraint_indicator_product] with e h
      rw [hΦ x1 deformed_anticommutator hx1 hx2, hΦ mixed_anticommutator_eq_scaled_delta y2 hy1 hy2]
      exact h.2.1.2.trans_le (mul_le_of_le_one_left (hD _ _) (by linarith [hr.1])))).2 (1 - r) (by
        filter_upwards [constraint_indicator_product] with e h
        rw [hΦ x1 deformed_anticommutator hx1 hx2, hΦ mixed_anticommutator_eq_scaled_delta y2 hy1 hy2]
        exact h.2.1.2)
    have t1 := I.exi_200 hw (Φ (x1, deformed_anticommutator)) ⟨u, valuation_polynomial_data⟩ (Φ (v1, v2))
    have t2 := I.exi_200 hw (Φ (x1, deformed_anticommutator)) (Φ (v1, v2)) ⟨u, valuation_polynomial_data⟩
    have matrix_submodule_bound_combined := I.exi_200 hw (Φ (v1, v2)) ⟨u, valuation_polynomial_data⟩ (Φ (mixed_anticommutator_eq_scaled_delta, y2))
    have integral_base_of_positive_level := I.exi_200 hw ⟨u, valuation_polynomial_data⟩ (Φ (v1, v2)) (Φ (mixed_anticommutator_eq_scaled_delta, y2))
    have cm := I.comm hw ⟨u, valuation_polynomial_data⟩ (Φ (v1, v2))
    dsimp only [is_metric_interpolant]
    constructor <;> linarith
  have h_le_3825 : ∀ s t, 0 ≤ s → 0 ≤ t → w (Φ (s, 0)) (Φ (s, t)) = t * L 0 := by
    intro s t hs ht
    have H : ∀ᶠ e in 𝓝[>] (0 : ℝ), D ((Φ (s, 0)).1 e) ((Φ (s, t)).1 e) = e * (t * L (e * s)) := by
      filter_upwards [invariant_eq_prod_one_sub_sq s 0 hs le_rfl, invariant_eq_prod_one_sub_sq s t hs ht] with e h0 h1
      rw [hΦ s 0 hs le_rfl, hΦ s t hs ht]
      linarith [h0.2.2.1, h1.2.2.1, I.exi_200 int_109 (G s 0 e) (i (γ (e * s))) (G s t e),
        I.exi_200 int_109 (i (γ (e * s))) (G s 0 e) (G s t e), I.comm int_109 (G s 0 e) (i (γ (e * s)))]
    exact le_antisymm (height_linear_forms_le _ _ _ _ ((hLc s hs).const_mul t) (H.mono fun e h => h.le))
      (hlo _ _ _ _ ((hLc s hs).const_mul t) (H.mono fun e h => h.ge))
  refine ⟨fun x y => w (Φ x) (Φ y), I.pull hw Φ, vanishing_of_homogeneous_saturation, fun s t t' hs ht h_loc_16547 => ?_,
    fun s s' t hs hs' ht => ?_, fun s s' hs hs' => ?_, fun a ha => ?_⟩ <;> beta_reduce
  · rcases h_loc_16547.eq_or_lt with rfl | hlt
    · rw [sub_self, zero_mul]
      exact I.self hw _
    have ht' : 0 < t' := ht.trans_lt hlt
    have hd := vanishing_of_homogeneous_saturation (s, 0) (s, t') (Prod.le_def.2 ⟨hs, le_rfl⟩) (Prod.le_def.2 ⟨hs, ht'.le⟩) (t / t')
      ⟨by positivity, (div_le_one ht').2 h_loc_16547⟩
    rw [show (1 - t / t') • ((s, 0) : ℝ × ℝ) + (t / t') • (s, t') = (s, t) from
      Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
        (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
            exact div_mul_cancel₀ _ ht'.ne')] at hd
    have h2 : w (Φ (s, t)) (Φ (s, t')) = (1 - t / t') * w (Φ (s, 0)) (Φ (s, t')) := hd.2
    rw [h2, h_le_3825 s t' hs ht'.le]
    linear_combination (-L 0) * div_mul_cancel₀ t ht'.ne'
  · refine height_linear_forms_le _ _ (fun _ => |s - s'|) _ tendsto_const_nhds ?_
    filter_upwards [invariant_eq_prod_one_sub_sq s t hs ht, invariant_eq_prod_one_sub_sq s' t hs' ht, pos, cont_diff_at_smul_fderiv_apply s, cont_diff_at_smul_fderiv_apply s', cont_diff_at_smul_fderiv_apply t] with e h1 h2 he eval_sum_smul_basis es' exists_unique_adic_variable_lift
    simp only [hΦ s t hs ht, hΦ s' t hs' ht]
    have c := I.conv int_109 ⟨by positivity, exists_unique_adic_variable_lift⟩ h1.2.1 h2.2.1
    rw [I.self int_109, h_loc_5300 _ _ ⟨by nlinarith, by linarith⟩ ⟨by nlinarith, by linarith⟩, ← mul_sub,
      abs_mul, abs_of_pos he] at c
    nlinarith [mul_nonneg (mul_nonneg he.le ht) (mul_nonneg he.le (abs_nonneg (s - s')))]
  · refine hlo _ _ (fun _ => |s - s'|) _ tendsto_const_nhds ?_
    filter_upwards [invariant_eq_prod_one_sub_sq s 0 hs le_rfl, invariant_eq_prod_one_sub_sq s' 0 hs' le_rfl, pos, cont_diff_at_smul_fderiv_apply s, cont_diff_at_smul_fderiv_apply s'] with e h1 h2 he eval_sum_smul_basis es'
    simp only [hΦ s 0 hs le_rfl, hΦ s' 0 hs' le_rfl]
    have t1 := I.exi_200 int_109 (i (γ (e * s))) (G s 0 e) (i (γ (e * s')))
    rw [h_loc_5300 _ _ ⟨by nlinarith, by linarith⟩ ⟨by nlinarith, by linarith⟩, ← mul_sub, abs_mul,
      abs_of_pos he] at t1
    linarith [h1.2.2.1, h2.2.2.1, I.exi_200 int_109 (G s 0 e) (G s' 0 e) (i (γ (e * s'))),
      I.comm int_109 (G s' 0 e) (i (γ (e * s')))]
  · obtain ⟨harnack_imaginary_part, polynomial_differentiation⟩ := ha
    have h_le_8729 : 0 ≤ 1 + a := by linarith
    refine height_linear_forms_le _ _ (fun e => L a + e) _ (by simpa using he0.const_add (L a)) ?_
    filter_upwards [invariant_eq_prod_one_sub_sq (1 + a) 0 h_le_8729 le_rfl, invariant_eq_prod_one_sub_sq 1 1 zero_le_one zero_le_one, pos, cont_diff_at_smul_fderiv_apply 1,
      he0.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < 2 - a))] with e h1 h2 he e1 e2
    simp only [hΦ (1 + a) 0 h_le_8729 le_rfl, hΦ 1 1 zero_le_one zero_le_one]
    have hr : e * 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, e1⟩
    have c := I.conv int_109 hr (h_loc_23444 (s := e * 1) (t := e + a) (u := e * (1 + a))
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hr (by ring)) h2.2.1
    rw [I.self int_109, hDA] at c
    have lp := exists_eval_growth_lipschitz (show e + a ∈ Icc (-1 : ℝ) 2 from ⟨by linarith, by linarith⟩)
      (show a ∈ Icc (-1 : ℝ) 2 from ⟨harnack_imaginary_part, polynomial_differentiation.le⟩)
    rw [add_sub_cancel_right, abs_of_pos he] at lp
    linarith [h1.2.2.1, mul_le_mul_of_nonneg_left lp he.le,
      I.exi_200 int_109 (G (1 + a) 0 e) (i (γ (e * (1 + a)))) (G 1 1 e),
      I.comm int_109 (G (1 + a) 0 e) (i (γ (e * (1 + a))))]

lemma CharZeroCoordinateData.flat {L} (hL : CharZeroCoordinateData S L) : ∃ N, NormalizedWeightCoordinates S N ∧ N (0, -1) = L 0 ∧
    ∀ a ∈ Ico (-1:ℝ) 2, N (a, -1) ≤ L a := by
  obtain ⟨w, hw, vanishing_of_homogeneous_saturation, exists_veronese_factorization, exists_linear_derivation_matrix, derivation_eq_zero_of_vacuum_relations, last⟩ := CharZeroCoordinateData.exists_hermitian_quadratic_potential I hL
  have mk : ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ q.2 → 0 ≤ q := fun q h1 h2 => Prod.le_def.2 ⟨h1, h2⟩
  have norm_sq_mul_pow_le_sum_of_squares : ∀ p q : ℝ × ℝ, 0 ≤ p → 0 ≤ q → w p q ≤ |p.1 - q.1| + |p.2 - q.2| * L 0 := by
    rintro ⟨p1, p2⟩ ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ ⟨hp1, hp2⟩ ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩
    have h2 : w (bracket_quadratic_form_le, p2) (bracket_quadratic_form_le, definable_formula_exists_arrays) = |p2 - definable_formula_exists_arrays| * L 0 := by
      rcases le_total p2 definable_formula_exists_arrays with h | h
      · rw [exists_veronese_factorization bracket_quadratic_form_le p2 definable_formula_exists_arrays tangent_size_one_of_height_axioms hp2 h, abs_of_nonpos (sub_nonpos.2 h)]
        ring
      · rw [I.comm hw, exists_veronese_factorization bracket_quadratic_form_le definable_formula_exists_arrays p2 tangent_size_one_of_height_axioms rat_norm_inv_two_le_one h, abs_of_nonneg (sub_nonneg.2 h)]
    show w (p1, p2) (bracket_quadratic_form_le, definable_formula_exists_arrays) ≤ |p1 - bracket_quadratic_form_le| + |p2 - definable_formula_exists_arrays| * L 0
    linarith [I.exi_200 hw (p1, p2) (bracket_quadratic_form_le, p2) (bracket_quadratic_form_le, definable_formula_exists_arrays), exists_linear_derivation_matrix p1 bracket_quadratic_form_le p2 hp1 tangent_size_one_of_height_axioms hp2]
  have he0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have mono : ∀ x y z : ℝ × ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → w (x + z) (y + z) ≤ w x y := by
    intro x y z hx hy hz
    have hT : Tendsto (fun r : ℝ => (1 - r) * w x y + r * (|x.1 - y.1| + |x.2 - y.2| * L 0))
        (𝓝[>] 0) (𝓝 (w x y)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop : Continuous fun r : ℝ =>
        (1 - r) * w x y + r * (|x.1 - y.1| + |x.2 - y.2| * L 0)).tendsto' 0 _ (by simp))
    refine ge_of_tendsto hT ?_
    filter_upwards [self_mem_nhdsWithin, he0.eventually (ge_mem_nhds one_pos)] with r hr hr1
    have hr : 0 < r := hr
    have pt : ∀ u : ℝ × ℝ, (1 - r) • u + r • (u + r⁻¹ • z) = u + z := fun u => by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_smul, one_smul]
      abel
    have hz' : 0 ≤ r⁻¹ • z := smul_nonneg (inv_nonneg.2 hr.le) hz
    have d1 := vanishing_of_homogeneous_saturation x (x + r⁻¹ • z) hx (add_nonneg hx hz') r ⟨hr.le, hr1⟩
    have d2 := vanishing_of_homogeneous_saturation y (y + r⁻¹ • z) hy (add_nonneg hy hz') r ⟨hr.le, hr1⟩
    rw [pt x] at d1
    rw [pt y] at d2
    have c := I.conv hw ⟨hr.le, hr1⟩ d1 d2
    have b := norm_sq_mul_pow_le_sum_of_squares (x + r⁻¹ • z) (y + r⁻¹ • z) (add_nonneg hx hz') (add_nonneg hy hz')
    simp only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub] at b
    nlinarith [mul_le_mul_of_nonneg_left b hr.le]
  have hom : ∀ (p x : ℝ × ℝ) (l : ℝ), 1 ≤ l → 0 ≤ x → 0 ≤ p + x →
      w (p + x) x ≤ w (p + l • x) (l • x) := by
    intro p x l hl hx hpx
    have analytic_at_of_local_condition : 0 < l := by linarith
    have hm : l⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.2 analytic_at_of_local_condition.le, inv_le_one_of_one_le₀ hl⟩
    have pt : ∀ u : ℝ × ℝ, (1 - l⁻¹) • (0 : ℝ × ℝ) + l⁻¹ • (l • u) = u := fun u => by
      rw [smul_zero, zero_add, smul_smul, inv_mul_cancel₀ analytic_at_of_local_condition.ne', one_smul]
    have d1 := vanishing_of_homogeneous_saturation 0 (l • (p + x)) le_rfl (smul_nonneg analytic_at_of_local_condition.le hpx) _ hm
    have d2 := vanishing_of_homogeneous_saturation 0 (l • x) le_rfl (smul_nonneg analytic_at_of_local_condition.le hx) _ hm
    rw [pt] at d1
    rw [pt] at d2
    have c := I.conv hw hm d1 d2
    rw [I.self hw, mul_zero, zero_add] at c
    have d3 := vanishing_of_homogeneous_saturation (l • x) (l • (p + x)) (smul_nonneg analytic_at_of_local_condition.le hx) (smul_nonneg analytic_at_of_local_condition.le hpx) _ hm
    rw [show (1 - l⁻¹) • (l • x) + l⁻¹ • (l • (p + x)) = p + l • x by
      rw [smul_smul, smul_smul, sub_mul, one_mul, inv_mul_cancel₀ analytic_at_of_local_condition.ne', one_smul, sub_smul,
        one_smul]
      abel] at d3
    have spe_100 := d3.1
    rw [I.comm hw (l • x) (l • (p + x))] at spe_100
    rw [I.comm hw (p + l • x) (l • x), spe_100]
    exact c
  have T : ∀ p x z : ℝ × ℝ, 0 < x.1 → 0 < x.2 → 0 ≤ p + x → 0 ≤ z →
      w (p + (x + z)) (x + z) = w (p + x) x := by
    intro p x z h1 h2 hpx hz
    have hx : 0 ≤ x := mk x h1.le h2.le
    have coordinate_height_bound_one : 0 ≤ z.1 := hz.1
    have hz2 : 0 ≤ z.2 := hz.2
    refine le_antisymm ?_ ?_
    · rw [← add_assoc]
      exact mono _ _ _ hpx hx hz
    have bracket_quadratic_form_le : z.1 / x.1 * x.1 = z.1 := div_mul_cancel₀ _ h1.ne'
    have definable_formula_exists_arrays : z.2 / x.2 * x.2 = z.2 := div_mul_cancel₀ _ h2.ne'
    have r1 := mul_nonneg (div_nonneg coordinate_height_bound_one h1.le) h2.le
    have r2 := mul_nonneg (div_nonneg hz2 h2.le) h1.le
    have h_loc_12021 : 0 ≤ (1 + (z.1 / x.1 + z.2 / x.2)) • x - (x + z) := mk _
      (by simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith)
      (by simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith)
    have m := mono (p + (x + z)) (x + z) _ (by rw [← add_assoc]; exact add_nonneg hpx hz)
      (add_nonneg hx hz) h_loc_12021
    rw [show p + (x + z) + ((1 + (z.1 / x.1 + z.2 / x.2)) • x - (x + z)) =
        p + (1 + (z.1 / x.1 + z.2 / x.2)) • x by abel,
      show x + z + ((1 + (z.1 / x.1 + z.2 / x.2)) • x - (x + z)) =
        (1 + (z.1 / x.1 + z.2 / x.2)) • x by abel] at m
    exact (hom p x _ (by linarith [div_nonneg coordinate_height_bound_one h1.le, div_nonneg hz2 h2.le]) hx hpx).trans m
  have ho : ∀ p : ℝ × ℝ, (0 : ℝ) < |p.1| + 1 ∧ (0 : ℝ) < |p.2| + 1 ∧
      0 ≤ p + (|p.1| + 1, |p.2| + 1) := fun p => ⟨by positivity, by positivity,
    mk _ (by show 0 ≤ p.1 + (|p.1| + 1); linarith [neg_abs_le p.1])
      (by show 0 ≤ p.2 + (|p.2| + 1); linarith [neg_abs_le p.2])⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ × ℝ → ℝ, ∀ p x : ℝ × ℝ, 0 < x.1 → 0 < x.2 → 0 ≤ p + x →
      N p = w (p + x) x := by
    refine ⟨fun p => w (p + (|p.1| + 1, |p.2| + 1)) (|p.1| + 1, |p.2| + 1), fun p x h1 h2 hpx => ?_⟩
    obtain ⟨c1, c2, hpc⟩ := ho p
    show w (p + (|p.1| + 1, |p.2| + 1)) (|p.1| + 1, |p.2| + 1) = w (p + x) x
    rw [← T p (|p.1| + 1, |p.2| + 1) x c1 c2 hpc (mk x h1.le h2.le),
      ← T p x (|p.1| + 1, |p.2| + 1) h1 h2 hpx (mk _ c1.le c2.le), add_comm x]
  have key : ∀ r, 0 < r → r ≤ 1 → ∀ p, N (r • p) = r * N p := by
    intro r h0 h1 p
    obtain ⟨c1, c2, hpx⟩ := ho p
    set o : ℝ × ℝ := (|p.1| + 1, |p.2| + 1)
    have hx : 0 ≤ o := mk o c1.le c2.le
    have eq : (1 - r) • o + r • (p + o) = r • p + o := by
      rw [smul_add, sub_smul, one_smul]
      abel
    have d := vanishing_of_homogeneous_saturation _ _ hx hpx r ⟨h0.le, h1⟩
    rw [eq] at d
    have hrx : 0 ≤ (1 - r) • o + r • (p + o) :=
      add_nonneg (smul_nonneg (by linarith) hx) (smul_nonneg h0.le hpx)
    rw [eq] at hrx
    rw [hN (r • p) o c1 c2 hrx, hN p o c1 c2 hpx, I.comm hw (r • p + o), d.1, I.comm hw o]
  refine ⟨N, ⟨?_, fun r hr p => ?_, ?_⟩, ?_, ?_⟩
  · refine I.lim (Filter.atTop : Filter ℕ)
      (fun n u v => w (u + ((n : ℝ), (n : ℝ))) (v + ((n : ℝ), (n : ℝ))))
      (fun n => I.pull hw fun u => u + ((n : ℝ), (n : ℝ))) (fun u v => tendsto_const_nhds.congr' ?_)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
      (|u.1| + |u.2| + |v.1| + |v.2|)] with n hn
    have a1 := neg_abs_le u.1
    have a2 := neg_abs_le u.2
    have a3 := neg_abs_le v.1
    have le_one_sub_inv_mul := neg_abs_le v.2
    have evr_100 := abs_nonneg u.1
    have blm_100 := abs_nonneg u.2
    have def_100 := abs_nonneg v.1
    have par_102 := abs_nonneg v.2
    have e : u - v + (v + ((n : ℝ), (n : ℝ))) = u + ((n : ℝ), (n : ℝ)) := by abel
    rw [hN (u - v) (v + ((n : ℝ), (n : ℝ))) (by show 0 < v.1 + n; linarith)
      (by show 0 < v.2 + n; linarith)
      (by rw [e]; exact mk _ (by show 0 ≤ u.1 + n; linarith) (by show 0 ≤ u.2 + n; linarith)), e]
  · rcases hr.eq_or_lt with rfl | hr
    · rw [zero_smul, zero_mul, hN 0 (1, 1) one_pos one_pos
        (by rw [zero_add]; exact mk _ zero_le_one zero_le_one), zero_add, I.self hw]
    rcases le_total r 1 with h1 | h1
    · exact key r hr h1 p
    have := key r⁻¹ (inv_pos.2 hr) (inv_le_one_of_one_le₀ h1) (r • p)
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at this
    rw [this, mul_inv_cancel_left₀ hr.ne']
  · apply le_antisymm
    · rw [hN (1, 0) (1, 1) one_pos one_pos (mk _ (by norm_num) (by norm_num))]
      have := norm_sq_mul_pow_le_sum_of_squares ((1, 0) + (1, 1)) (1, 1) (mk _ (by norm_num) (by norm_num))
        (mk _ zero_le_one zero_le_one)
      norm_num at this ⊢
      linarith
    have lt : Tendsto (fun t : ℝ => 1 - 2 * t * L 0) (𝓝[>] 0) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun t : ℝ => 1 - 2 * t * L 0).tendsto' 0 1 (by simp))
    refine le_of_tendsto lt ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    rw [hN (1, 0) (1, t) one_pos ht (mk _ (by norm_num) (by show (0 : ℝ) ≤ 0 + t; linarith)),
      show ((1 : ℝ), (0 : ℝ)) + (1, t) = (2, t) by rw [Prod.mk_add_mk]; norm_num]
    have h0 : (1 : ℝ) ≤ w (2, 0) (1, 0) := by
      have := derivation_eq_zero_of_vacuum_relations 2 1 (by norm_num) (by norm_num)
      norm_num at this
      exact this
    linarith [I.exi_200 hw (2, 0) (2, t) (1, 0), I.exi_200 hw (2, t) (1, t) (1, 0),
      exists_veronese_factorization 2 0 t (by norm_num) le_rfl ht.le, exists_veronese_factorization 1 0 t (by norm_num) le_rfl ht.le,
      I.comm hw (1, t) (1, 0)]
  · rw [hN (0, -1) (1, 1) one_pos one_pos (mk _ (by norm_num) (by norm_num)),
      show ((0 : ℝ), (-1 : ℝ)) + (1, 1) = (1, 0) by rw [Prod.mk_add_mk]; norm_num,
      exists_veronese_factorization 1 0 1 zero_le_one le_rfl zero_le_one]
    ring
  · rintro a ⟨harnack_imaginary_part, polynomial_differentiation⟩
    rw [hN (a, -1) (1, 1) one_pos one_pos (mk _ (by show 0 ≤ a + 1; linarith) (by norm_num)),
      show ((a, -1) + (1, 1) : ℝ × ℝ) = (1 + a, 0) from Prod.ext (add_comm a 1) (by norm_num)]
    exact last a ⟨harnack_imaginary_part, polynomial_differentiation⟩
end PadicComplexValuation.M
