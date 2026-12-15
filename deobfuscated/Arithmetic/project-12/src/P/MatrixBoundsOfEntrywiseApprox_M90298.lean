import P.SeparatingFormFamily_M29179
import P.PpCompPerm_M96107

noncomputable section
namespace w_arith.distance_configuration_condition
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
theorem sum_compl_eq_zero_of_nonneg : sum_109 (0 : Γ) = 0 := by simp [sum_109]
section
variable (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g : F} {Y : Γ}
theorem mem_102 (hY : sum_109 Y = 0) (h : S.w d g ≤ Y) : S.wei_121 g ≤ Y := by
  rcases eq_or_ne g 0 with rfl | n
  · simp
  have pol_105 : Y ≠ 0 := fun z => n (by simpa [z] using h)
  rw [weight_le_of_valuation_le (by simpa) pol_105] at h ⊢
  rw [S.size] at h
  exact h.imp_right fun c => ⟨c.1, by rw [hY, S.sum_compl_eq_zero_1]⟩
theorem domain_iff_le_exponent (hY : sum_109 Y = 0) (h : Y ≤ S.w d g) : Y ≤ S.wei_121 g := by
  rcases eq_or_ne Y 0 with rfl | pol_105
  · exact zero_le'
  have n : g ≠ 0 := fun z => pol_105 (by simpa [z] using h)
  rw [weight_le_of_valuation_le pol_105 (by simpa)] at h ⊢
  rw [S.size] at h
  exact h.imp_right fun c => ⟨c.1, by rw [hY, S.sum_compl_eq_zero_1]⟩
theorem directional_lt_of_order_zero (hY : sum_109 Y = 0) (h : S.wei_121 g < Y) : S.w d g < Y := lt_of_not_ge fun z => h.not_ge (domain_iff_le_exponent S d hY z)
theorem directional_le_of_order_nonneg (hY : sum_109 Y = 0) (h : S.wei_121 g ≤ Y) (h' : 0 ≤ sum_109 (S.w d g)) : S.w d g ≤ Y := by
  rcases h.lt_or_eq with c | rfl
  · exact (directional_lt_of_order_zero S d hY c).le
  rcases eq_or_ne g 0 with rfl | n
  · simp
  exact (weight_le_of_valuation_le (by simpa) (by simpa)).2 (.inr ⟨S.size _ _, by rwa [S.sum_compl_eq_zero_1]⟩)
theorem power_series_map_of_derivations (h : sum_109 (S.w d g) = 0) : S.w d g = S.wei_121 g := le_antisymm (domain_iff_le_exponent S d h le_rfl) (mem_102 S d h le_rfl)
theorem weight_algebra_map (c : K) : S.w d (algebraMap K F c) = S.wei_121 (algebraMap K F c) := power_series_map_of_derivations S d (S.const d c)
theorem mab_100 {h : F} (a : S.wei_121 (h - g) < S.wei_121 g) : S.w d h = S.w d g :=
  (S.w d).map_eq_of_sub_lt (DirectionalValuationData.dir_102 S d a)
theorem generic_relations_of_coeff_bounds (h : ∀ d, 0 ≤ sum_109 (S.w d g)) : sum_109 (S.w d g) = 0 := eq_zero_of_finsum_nonpos (S.fin g) h (S.sum g).le d
theorem flat (f : S.Dir → F) (hY : sum_109 Y = 0) (h1 : ∀ d', S.wei_121 (f d' - f d) < S.wei_121 (f d)) (h2 : ∀ d', S.w d' (f d') ≤ Y)
    (h3 : S.w d (f d) = Y) (d' : S.Dir) : S.w d' (f d') = Y := by
  have e : S.wei_121 (f d) = Y := (power_series_map_of_derivations S d (h3 ▸ hY)).symm.trans h3
  have n : f d ≠ 0 := fun z => by simpa [z] using h1 d
  rw [mab_100 S d' (h1 d'), power_series_map_of_derivations S d' (generic_relations_of_coeff_bounds S d' fun c => ?_), e]
  have := h2 c
  rw [mab_100 S c (h1 c), ← e, weight_le_of_valuation_le (by simpa) (by simpa), S.size, S.sum_compl_eq_zero_1] at this
  exact (this.resolve_left (lt_irrefl _)).2
theorem directional_weighted_fiber_estimate_1 : WeightedFiberEstimate 2 S.wei_121 (S.δ d) where
  add g h := by
    rcases max_choice (S.w d g) (S.w d h) with c | c <;> have := (S.ap d).add g h <;> rw [c, ← map_mul] at this <;>
      refine (DirectionalValuationData.weight_gap_mono S d this).trans ?_ <;> rw [map_mul]
    exacts [mul_le_mul' le_rfl (le_max_left _ _), mul_le_mul' le_rfl (le_max_right _ _)]
  mul g h := by simpa only [map_mul] using DirectionalValuationData.weight_gap_mono S d (h := (2 : ℕ) * (g * h)) (by simpa only [map_mul] using (S.ap d).mul g h)
  prime := by simpa only [map_mul] using DirectionalValuationData.weight_gap_mono S d (h := (2 : ℕ) * (2 : ℕ)) (by simpa only [map_mul] using (S.ap d).prime)
theorem base_quadratic_valuation_estimates {q : F → F} (h : QuadraticValuationEstimates (S.w d) (S.δ d) q) : QuadraticValuationEstimates S.wei_121 (S.δ d) q where
  bound g := (DirectionalValuationData.weight_gap_mono S d ((h.bound g).trans_eq (map_pow _ _ _).symm)).trans_eq (map_pow _ _ _)
  add x y := by
    rcases max_choice (S.w d x) (S.w d y) with c | c <;> have := h.add x y <;> rw [c, ← map_pow, ← map_mul] at this <;>
      refine (DirectionalValuationData.weight_gap_mono S d this).trans ?_ <;> rw [map_mul, map_pow]
    exacts [mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) 2),
      mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) 2)]
  mul x y := by
    have := h.mul x y
    rw [← map_mul, ← map_pow, ← map_mul] at this ⊢
    exact DirectionalValuationData.weight_gap_mono S d this
theorem base_valuation_error_le (d' : S.Dir) : ∃ φ, ∀ g, S.wei_121 (S.δ d' g - S.δ d g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := by
  obtain ⟨φ, h⟩ := S.compat d
  obtain ⟨φ', h'⟩ := S.compat d'
  refine ⟨φ' - φ, fun g => ?_⟩
  have := S.wei_121.map_sub_le (h' g) (h g)
  rw [Nat.cast_ofNat] at this
  exact (congrArg S.wei_121 (by ring)).trans_le this
end
theorem valuation_pow_sub_lt (w : Valuation F Γ) {a x y : F} {n : ℕ} (h : w (a * (y - x) ^ n) < w (a * x ^ n)) :
    w (a * y ^ n - a * x ^ n) < w (a * x ^ n) := by
  rw [map_mul, map_mul, map_pow, map_pow] at h
  have a0 : 0 < w a := zero_lt_iff.2 fun z => by simp [z] at h
  have b := lt_of_pow_lt_pow_left₀ n zero_le' (lt_of_mul_lt_mul_left h zero_le')
  have x0 : 0 < w x := zero_le'.trans_lt b
  rw [← mul_sub, map_mul, map_mul]
  refine mul_lt_mul_of_pos_left ?_ a0
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show y ^ (n + 1) - x ^ (n + 1) = y * (y ^ n - x ^ n) + x ^ n * (y - x) by ring]
    refine w.map_add_lt ?_ ?_
    · rw [pow_succ', map_mul, map_mul, w.map_eq_of_sub_lt b]; exact mul_lt_mul_of_pos_left ih x0
    · rw [pow_succ, map_mul, map_mul]; exact mul_lt_mul_of_pos_left b (by rw [map_pow]; exact pow_pos x0 n)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T)
abbrev DualDerivationBasis : Type := Σ x, (C.S x).Dir
abbrev W (e : DualDerivationBasis C) : Valuation F Γ := (C.S e.1).w e.2
abbrev det_linear_evaluations_eq_det_mul_det (e : DualDerivationBasis C) : F → F := (C.S e.1).δ e.2
abbrev IsTerm (e : DualDerivationBasis C) : Set F := T (det_linear_evaluations_eq_det_mul_det C e) (C.q e.1 e.2)
theorem weighted_part_degree_four {e e' : DualDerivationBasis C} (he : C.Edge e e') {g : F} (hg : g ∈ IsTerm C e) (h : sum_109 (W C e g) = 0) :
    W C e' g = W C e g := by
  rcases eq_or_ne g 0 with rfl | n
  · simp
  obtain ⟨-, -, l, -, b⟩ := C.edge e e' he
  exact eq_of_coordinates_eq (by simpa) (by simpa) (by rw [(b g hg).2.1, h]; simp) (by rw [(b g hg).1, h]; simp)
theorem directional_le_iff_of_ratio_mem {e e' : DualDerivationBasis C} (he : C.Edge e e') {x y : F} (hy : y ≠ 0) (h : x / y ∈ IsTerm C e) :
    W C e x ≤ W C e y ↔ W C e' x ≤ W C e' y := by
  obtain ⟨-, -, _, -, b⟩ := C.edge _ _ he
  have := (b _ h).2.2
  rwa [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)),
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))] at this
theorem eq_of_valuation_sub_lt_one (c : K) (h : ∀ e, algebraMap K F c ∈ IsTerm C e) (x y : C.V) :
    (C.S y).wei_121 (algebraMap K F c) = (C.S x).wei_121 (algebraMap K F c) :=
  C.eventually_transfer_to_alg_closed_fields (fun y => (C.S y).wei_121 (algebraMap K F c) = (C.S x).wei_121 (algebraMap K F c)) (fun e e' he b => by
    rw [← b, ← weight_algebra_map _ e.2, ← weight_algebra_map _ e'.2]; exact weighted_part_degree_four C he (h e) ((C.S e.1).const _ _)) rfl y
theorem dual_basis_valuation_bound (f : DualDerivationBasis C → F) {Y : Γ} (pol_105 : Y ≠ 0) (hY : sum_109 Y = 0) (hT : ∀ e, f e = 0 ∨ f e ∈ IsTerm C e)
    (hE : ∀ e e', C.Edge e e' → f e' = f e)
    (hC : ∀ x d d', Y < (C.S x).wei_121 (f ⟨x, d⟩) → (C.S x).wei_121 (f ⟨x, d'⟩ - f ⟨x, d⟩) < (C.S x).wei_121 (f ⟨x, d⟩))
    (hN : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ sum_109 (W C e (f e))) :
    (∀ e, W C e (f e) ≤ Y) ∨ ∀ e, Y < W C e (f e) ∧ sum_109 (W C e (f e)) = 0 := by
  have key : ∀ e : DualDerivationBasis C, f e ≠ 0 → (Y < (C.S e.1).wei_121 (f e) ↔ eta_100 Y < eta_100 (W C e (f e))) := fun e n => by
    rw [lt_iff_lex_of_ne_zero pol_105 (by simpa), (C.S e.1).size, hY, (C.S e.1).sum_compl_eq_zero_1]; simp
  have ev : ∀ e e', C.Edge e e' → W C e (f e) ≠ 0 → W C e' (f e') ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      eta_100 (W C e' (f e')) = eta_100 (W C e (f e)) - l * sum_109 (W C e (f e)) := fun e e' he n => by
    rw [hE e e' he]; exact C.valuation_sub_lt_one_of_edge he ((hT e).resolve_left (by simpa using n)) n
  by_cases h : ∃ e : DualDerivationBasis C, Y < (C.S e.1).wei_121 (f e)
  · obtain ⟨e0, h⟩ := h
    have n0 : f e0 ≠ 0 := fun z => by simp [z] at h
    obtain ⟨Z, -, rational_matrix_subspace_power_bounds, int_109⟩ := C.max (fun e => W C e (f e)) (fun r => eta_100 Y < r) (fun _ _ => lt_of_lt_of_le)
      (fun x d n b => by
        have n' : f ⟨x, d⟩ ≠ 0 := by simpa using n
        have c := fun d' => mab_100 (C.S x) d' (hC x d d' ((key ⟨x, d⟩ n').2 b))
        refine ⟨fun d' => ⟨(c d').trans_ne (by simpa), ?_⟩, fun z d' => ?_⟩
        · exact (congrArg eta_100 (c d')).trans (((C.S x).size _ _).trans ((C.S x).size _ _).symm)
        · exact (congrArg sum_109 (c d')).trans (generic_relations_of_coeff_bounds _ _ fun d'' => (z d'').trans_eq (congrArg sum_109 (c d''))))
      ev hN (e0 := e0) (by simpa using n0) ((key e0 n0).1 h)
    refine Or.inr fun e => ⟨?_, (congrArg sum_109 (int_109 e)).trans rational_matrix_subspace_power_bounds⟩
    exact (lt_of_not_ge fun z => h.not_ge (mem_102 _ _ hY z)).trans_eq ((int_109 e0).trans (int_109 e).symm)
  · refine Or.inl fun e => le_of_not_gt fun z => ?_
    have n : W C e (f e) ≠ 0 := (zero_le'.trans_lt z).ne'
    have b : ¬ 0 ≤ sum_109 (W C e (f e)) := fun c => z.not_ge (directional_le_of_order_nonneg _ _ hY (le_of_not_gt fun c' => h ⟨e, c'⟩) c)
    obtain ⟨e', he⟩ := (hN e).resolve_right b
    obtain ⟨n', l, analytic_at_of_local_condition, hl⟩ := ev e e' he n
    refine h ⟨e', (key e' (by simpa using n')).2 ?_⟩
    have evr_100 : eta_100 Y ≤ eta_100 (W C e (f e)) := ((lt_iff_lex_of_ne_zero pol_105 n).1 z).elim le_of_lt fun c => c.1.le
    have blm_100 : ((sum_109 (W C e (f e)) : ℤ) : ℝ) < 0 := by exact_mod_cast not_le.1 b
    nlinarith
structure BoundaryClosedFlags (norm_sq_mul_pow_le_sum_of_squares : C.V → Prop) (A : DualDerivationBasis C → Prop) : Prop where
  edge : ∀ e e', C.Edge e e' → A e → A e'
  inner : ∀ x, ¬ norm_sq_mul_pow_le_sum_of_squares x → ∀ d d', A ⟨x, d⟩ → A ⟨x, d'⟩
  ex : ∃ e : DualDerivationBasis C, norm_sq_mul_pow_le_sum_of_squares e.1
variable {C} {norm_sq_mul_pow_le_sum_of_squares : C.V → Prop} {A : DualDerivationBasis C → Prop} (R : BoundaryClosedFlags C norm_sq_mul_pow_le_sum_of_squares A) (f : (F → F) → F) {Y : Γ} (pol_105 : Y ≠ 0)
  (hY : sum_109 Y = 0) (hT : ∀ e, f (det_linear_evaluations_eq_det_mul_det C e) ∈ IsTerm C e)
include R hY hT
include pol_105 in
theorem BoundaryClosedFlags.le (hC : ∀ x, ¬ norm_sq_mul_pow_le_sum_of_squares x → ∀ d d', A ⟨x, d⟩ → Y < (C.S x).wei_121 (f ((C.S x).δ d)) →
      (C.S x).wei_121 (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).wei_121 (f ((C.S x).δ d)))
    (hB : ∀ e : DualDerivationBasis C, norm_sq_mul_pow_le_sum_of_squares e.1 → A e → (C.S e.1).wei_121 (f (det_linear_evaluations_eq_det_mul_det C e)) ≤ Y)
    (hN : ∀ e, A e → (∃ e', C.Edge e e') ∨ 0 ≤ sum_109 (W C e (f (det_linear_evaluations_eq_det_mul_det C e)))) (e : DualDerivationBasis C) (h : A e) :
    W C e (f (det_linear_evaluations_eq_det_mul_det C e)) ≤ Y := by
  have b : ∀ e : DualDerivationBasis C, norm_sq_mul_pow_le_sum_of_squares e.1 → (C.S e.1).wei_121 (if A e then f (det_linear_evaluations_eq_det_mul_det C e) else 0) ≤ Y := fun e c => by
    split_ifs with z
    exacts [hB e c z, by simp]
  rcases dual_basis_valuation_bound C (fun e => if A e then f (det_linear_evaluations_eq_det_mul_det C e) else 0) pol_105 hY
    (fun e => (Classical.em (A e)).elim (fun z => Or.inr (by rw [if_pos z]; exact hT e)) fun z => Or.inl (if_neg z))
    (fun e e' he => if_congr ⟨R.edge _ _ (C.symm _ _ he), R.edge _ _ he⟩ (congrArg f (C.edge _ _ he).1.symm) rfl)
    (fun x d d' c => by
      have nb : ¬ norm_sq_mul_pow_le_sum_of_squares x := fun z => c.not_ge (b ⟨x, d⟩ z)
      have a : A ⟨x, d⟩ := by_contra fun z => by simp [z] at c
      simp only [if_pos a, if_pos (R.inner x nb d d' a)] at c ⊢
      exact hC x nb d d' a c)
    (fun e => (Classical.em (A e)).elim (fun z => by simp only [if_pos z]; exact hN e z) fun z => Or.inr (by simp [z, sum_compl_eq_zero_of_nonneg]))
    with c | c
  · simpa only [if_pos h] using c e
  · obtain ⟨e0, h0⟩ := R.ex
    exact ((c e0).1.not_ge ((power_series_map_of_derivations _ _ (c e0).2).trans_le (b e0 h0))).elim
theorem BoundaryClosedFlags.top (hC : ∀ x, ¬ norm_sq_mul_pow_le_sum_of_squares x → ∀ d d', A ⟨x, d⟩ → Y ≤ (C.S x).wei_121 (f ((C.S x).δ d)) →
      (C.S x).wei_121 (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).wei_121 (f ((C.S x).δ d)))
    (h : ∀ e, A e → W C e (f (det_linear_evaluations_eq_det_mul_det C e)) ≤ Y) : BoundaryClosedFlags C norm_sq_mul_pow_le_sum_of_squares fun e => A e ∧ W C e (f (det_linear_evaluations_eq_det_mul_det C e)) = Y where
  edge e e' he a := ⟨R.edge _ _ he a.1, (congrArg (fun δ => W C e' (f δ)) (C.edge _ _ he).1.symm).trans
    ((weighted_part_degree_four C he (hT e) ((congrArg sum_109 a.2).trans hY)).trans a.2)⟩
  inner x nb d d' a := ⟨R.inner x nb d d' a.1, flat (C.S x) d (fun d => f ((C.S x).δ d)) hY
    (fun d' => hC x nb d d' a.1 (domain_iff_le_exponent _ d hY a.2.ge)) (fun d' => h ⟨x, d'⟩ (R.inner x nb d d' a.1)) a.2 d'⟩
  ex := R.ex
omit hY hT in
theorem BoundaryClosedFlags.valuation_eq_one_and_power_bound {e : DualDerivationBasis C} (h : A e) : ∃ e', norm_sq_mul_pow_le_sum_of_squares e'.1 ∧ A e' := by
  by_contra c
  have nb : ∀ e', A e' → ¬ norm_sq_mul_pow_le_sum_of_squares e'.1 := fun e' a z => c ⟨e', z, a⟩
  obtain ⟨e0, h0⟩ := R.ex
  obtain ⟨d, a⟩ := C.eventually_transfer_to_alg_closed_fields (fun x => ∃ d, A ⟨x, d⟩) (fun e e' he ⟨d, a⟩ =>
    ⟨e'.2, R.edge _ _ he (R.inner _ (nb _ a) d e.2 a)⟩) (x := e.1) ⟨e.2, h⟩ e0.1
  exact nb _ a h0

end w_arith.distance_configuration_condition
