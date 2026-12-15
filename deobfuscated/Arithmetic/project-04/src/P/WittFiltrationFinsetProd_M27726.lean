module
public import P.ExistsJointModularModel_M48907

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.MatrixImplicationChain.Siegel_1
open Module AbcStatement_1 Filter w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion w_arith.V.weighted_order_bound.is_surjective_mod_prime w_arith.V.weighted_order_bound.MatrixImplicationChain

theorem rat_height_eq_log_max_1 (q : ℚ) : ht q = Real.log (max q.num.natAbs q.den : ℕ) := by
  unfold ht; rw [Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]

theorem max_num_den_eq_exp_height (q : ℚ) : ((max q.num.natAbs q.den : ℕ) : ℝ) = Real.exp (ht q) := by
  rw [rat_height_eq_log_max_1, Real.exp_log (Nat.cast_pos.2 (lt_of_lt_of_le q.pos (le_max_right _ _)))]

theorem den_le_exp_height (q : ℚ) : (q.den : ℝ) ≤ Real.exp (ht q) := by
  rw [← max_num_den_eq_exp_height]; exact_mod_cast le_max_right _ _

theorem abs_num_le_exp_height (q : ℚ) : |(q.num : ℝ)| ≤ Real.exp (ht q) := by
  rw [← max_num_den_eq_exp_height]
  have h : (q.num.natAbs : ℝ) ≤ ((max q.num.natAbs q.den : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  rwa [Nat.cast_natAbs, Int.cast_abs] at h

theorem height_le_of_log_house {z : ℤ} {M : ℝ} (hM : 1 ≤ M) (hz : |(z : ℝ)| ≤ M) : ht (z : ℚ) ≤ Real.log M := by
  rw [rat_height_eq_log_max_1, Rat.num_intCast, Rat.den_intCast]
  refine Real.log_le_log (by positivity) ?_
  rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, Nat.cast_one]
  exact max_le hz hM

def rational_bound (q : ℚ) (R : ℝ) : Prop := ∃ z : ℤ, (z : ℚ) = q ∧ |(z : ℝ)| ≤ R

theorem rational_bound.mono {q : ℚ} {R R' : ℝ} (h : rational_bound q R) (hR : R ≤ R') : rational_bound q R' :=
  let ⟨z, hz, hb⟩ := h; ⟨z, hz, hb.trans hR⟩

theorem rational_bound.add {a b : ℚ} {R R' : ℝ} (ha : rational_bound a R) (hb : rational_bound b R') : rational_bound (a + b) (R + R') := by
  obtain ⟨z, rfl, hz⟩ := ha
  obtain ⟨z', rfl, hz'⟩ := hb
  exact ⟨z + z', by push_cast; ring, by push_cast; exact (abs_add_le _ _).trans (add_le_add hz hz')⟩

theorem rational_bound.mul {a b : ℚ} {R R' : ℝ} (ha : rational_bound a R) (hb : rational_bound b R') : rational_bound (a * b) (R * R') := by
  obtain ⟨z, rfl, hz⟩ := ha
  obtain ⟨z', rfl, hz'⟩ := hb
  refine ⟨z * z', by push_cast; ring, ?_⟩
  push_cast
  rw [abs_mul]
  exact mul_le_mul hz hz' (abs_nonneg _) ((abs_nonneg _).trans hz)

theorem rational_bound.natCast (n : ℕ) : rational_bound n n := ⟨n, by push_cast; rfl, by simp⟩

theorem rational_bound.pol_100 {σ : Type} (S : Finset σ) (f : σ → ℚ) (R : σ → ℝ) (h : ∀ s ∈ S, rational_bound (f s) (R s)) :
    rational_bound (∑ s ∈ S, f s) (∑ s ∈ S, R s) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add (ih fun s hs => h s (Finset.mem_insert_of_mem hs))

theorem rational_bound.witt_filtration_finset_prod {σ : Type} (S : Finset σ) (f : σ → ℚ) (R : σ → ℝ) (h : ∀ s ∈ S, rational_bound (f s) (R s)) :
    rational_bound (∏ s ∈ S, f s) (∏ s ∈ S, R s) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a S)).mul (ih fun s hs => h s (Finset.mem_insert_of_mem hs))

theorem rational_bound.pow {a : ℚ} {R : ℝ} (h : rational_bound a R) (n : ℕ) : rational_bound (a ^ n) (R ^ n) := by
  induction n with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem den_mul_rat_bound (q : ℚ) : rational_bound (q.den * q) (Real.exp (ht q)) :=
  ⟨q.num, by rw [mul_comm, Rat.mul_den_eq_num], abs_num_le_exp_height q⟩

theorem exists_clear_denominators {τ : Type} [Fintype τ] {N : ℕ} (S : τ → Finset (Fin N →₀ ℕ)) (γ : τ → (Fin N →₀ ℕ) → ℚ)
    (g : Fin N → ℚ) (d : ℕ) (B₁ B₂ : ℝ) (hd : ∀ s, ∀ α ∈ S s, ∀ n, α n ≤ d)
    (hγ : ∀ s, ∀ α ∈ S s, ht (γ s α) ≤ B₁) (hg : ∀ n, ht (g n) ≤ B₂) :
    ∃ Q : ℚ, Q ≠ 0 ∧ ∀ s, rational_bound (Q * ∑ α ∈ S s, γ s α * ∏ n, g n ^ α n)
      ((S s).card * (Real.exp (((∑ s, (S s).card : ℕ) + 1) * B₁) * Real.exp B₂ ^ (N * d))) := by
  classical
  set Γ : ℕ := ∏ s, ∏ α ∈ S s, (γ s α).den with hΓ
  set Δ : ℕ := ∏ n, (g n).den ^ d with hΔ
  have h_lt_1355 : 0 < Γ := Finset.prod_pos fun s _ => Finset.prod_pos fun α _ => (γ s α).pos
  have h_lt_1169 : 0 < Δ := Finset.prod_pos fun n _ => pow_pos (g n).pos d
  have h_loc_23877 : (Γ : ℝ) ≤ Real.exp ((∑ s, (S s).card : ℕ) * B₁) := by
    rw [Real.exp_nat_mul, hΓ]
    push_cast
    calc ∏ s, ∏ α ∈ S s, ((γ s α).den : ℝ) ≤ ∏ s, ∏ α ∈ S s, Real.exp B₁ := by
          gcongr with s _ α hα
          exact (den_le_exp_height _).trans (Real.exp_le_exp.2 (hγ s α hα))
      _ = Real.exp B₁ ^ (∑ s, (S s).card) := by
          simp only [Finset.prod_const]; exact Finset.prod_pow_eq_pow_sum _ _ _
  refine ⟨(Γ : ℚ) * Δ, by positivity, fun s => ?_⟩
  have key : ∀ α ∈ S s, rational_bound ((Γ : ℚ) * Δ * (γ s α * ∏ n, g n ^ α n))
      (Real.exp (((∑ s, (S s).card : ℕ) + 1) * B₁) * Real.exp B₂ ^ (N * d)) := by
    intro α hα
    have hsplit : (Γ : ℚ) * Δ * (γ s α * ∏ n, g n ^ α n) =
        ((Γ : ℚ) * γ s α) * ∏ n, (((g n).den : ℚ) ^ (d - α n) * (((g n).den : ℚ) * g n) ^ α n) := by
      have h : ∀ n, ((g n).den : ℚ) ^ (d - α n) * (((g n).den : ℚ) * g n) ^ α n =
          ((g n).den : ℚ) ^ d * g n ^ α n := by
        intro n; rw [mul_pow, ← mul_assoc, pow_sub_mul_pow _ (hd s α hα n)]
      simp_rw [h, Finset.prod_mul_distrib, hΔ]
      push_cast
      ring
    rw [hsplit]
    refine rational_bound.mul ?_ ?_
    · obtain ⟨Γ', h_loc_25132⟩ : (γ s α).den ∣ Γ :=
        (Finset.dvd_prod_of_mem _ hα).trans
          (Finset.dvd_prod_of_mem (fun s => ∏ α ∈ S s, (γ s α).den) (Finset.mem_univ s))
      have h1 : Γ' ≤ Γ := Nat.le_of_dvd h_lt_1355 ⟨(γ s α).den, by rw [h_loc_25132, mul_comm]⟩
      have h2 : (Γ' : ℝ) ≤ Real.exp ((∑ s, (S s).card : ℕ) * B₁) := (by exact_mod_cast h1 : (Γ' : ℝ) ≤ Γ).trans h_loc_23877
      have h3 : (Γ : ℚ) * γ s α = (Γ' : ℚ) * (((γ s α).den : ℚ) * γ s α) := by
        rw [h_loc_25132]; push_cast; ring
      rw [h3, add_mul, one_mul, Real.exp_add]
      exact ((rational_bound.natCast Γ').mono h2).mul ((den_mul_rat_bound _).mono (Real.exp_le_exp.2 (hγ s α hα)))
    · have h : Real.exp B₂ ^ (N * d) = ∏ n : Fin N, (Real.exp B₂ ^ (d - α n) * Real.exp B₂ ^ α n) := by
        rw [Finset.prod_congr rfl fun n _ => pow_sub_mul_pow _ (hd s α hα n), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm d N]
      rw [h]
      refine rational_bound.witt_filtration_finset_prod _ _ _ fun n _ => ?_
      exact (((rational_bound.natCast _).mono ((den_le_exp_height _).trans (Real.exp_le_exp.2 (hg n)))).pow _).mul
        (((den_mul_rat_bound _).mono (Real.exp_le_exp.2 (hg n))).pow _)
  have := rational_bound.pol_100 (S s) _ _ key
  rw [Finset.sum_const, nsmul_eq_mul] at this
  rwa [Finset.mul_sum]

section Kernel
attribute [local instance] Matrix.seminormedAddCommGroup

theorem exists_small_kernel_vector_2 {ρ β : Type} [Fintype ρ] [Fintype β] (M : Matrix ρ β ℤ) (B T : ℝ) (hB : 0 ≤ B)
    (hM : ∀ e b, |(M e b : ℝ)| ≤ Real.exp B) (hcard : Fintype.card ρ < Fintype.card β)
    (hsize : (Fintype.card ρ : ℝ) * (Real.log (Fintype.card β) + B) ≤
      ((Fintype.card β : ℝ) - Fintype.card ρ) * T) :
    ∃ t : β → ℤ, t ≠ 0 ∧ M.mulVec t = 0 ∧ ∀ b, |(t b : ℝ)| ≤ Real.exp T := by
  classical
  have hβ : 0 < Fintype.card β := lt_of_le_of_lt (Nat.zero_le _) hcard
  obtain ⟨b₀⟩ := Fintype.card_pos_iff.1 hβ
  have hpos : (0 : ℝ) < Fintype.card β := by exact_mod_cast hβ
  have hd : (0 : ℝ) < (Fintype.card β : ℝ) - Fintype.card ρ := by
    have : (Fintype.card ρ : ℝ) < Fintype.card β := by exact_mod_cast hcard
    linarith
  have hT : 0 ≤ T := by
    have hl : 0 ≤ Real.log (Fintype.card β) := Real.log_natCast_nonneg _
    have h0 : 0 ≤ (Fintype.card ρ : ℝ) * (Real.log (Fintype.card β) + B) := by positivity
    by_contra hT
    have : ((Fintype.card β : ℝ) - Fintype.card ρ) * T < 0 := mul_neg_of_pos_of_neg hd (lt_of_not_ge hT)
    linarith
  rcases Nat.eq_zero_or_pos (Fintype.card ρ) with hm | hm
  · have : IsEmpty ρ := Fintype.card_eq_zero_iff.1 hm
    refine ⟨Pi.single b₀ 1, fun h => by simpa using congrFun h b₀, funext fun e => isEmptyElim e, fun b => ?_⟩
    refine le_trans ?_ (Real.one_le_exp hT)
    by_cases hb : b = b₀
    · subst hb; simp
    · simp [hb]
  · obtain ⟨t, exc_101, h_loc_6215, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le M hcard hm
    refine ⟨t, exc_101, h_loc_6215, fun b => le_trans ?_ (le_trans hnorm ?_)⟩
    · have := norm_le_pi_norm t b
      rwa [Int.norm_eq_abs] at this
    · have h_loc_12930 : max 1 ‖M‖ ≤ Real.exp B := max_le (Real.one_le_exp hB)
        ((Matrix.norm_le_iff (Real.exp_pos B).le).2 fun e b => by rw [Int.norm_eq_abs]; exact hM e b)
      calc _ ≤ ((Fintype.card β : ℝ) * Real.exp B) ^ ((Fintype.card ρ : ℝ) / ((Fintype.card β : ℝ) - Fintype.card ρ)) :=
            Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left h_loc_12930 hpos.le) (by positivity)
        _ = Real.exp ((Real.log (Fintype.card β) + B) *
              ((Fintype.card ρ : ℝ) / ((Fintype.card β : ℝ) - Fintype.card ρ))) := by
            rw [Real.rpow_def_of_pos (by positivity), Real.log_mul hpos.ne' (Real.exp_pos B).ne', Real.log_exp]
        _ ≤ Real.exp T := by
            refine Real.exp_le_exp.2 ?_
            rw [mul_div_assoc', div_le_iff₀ hd]
            linarith

end Kernel

def count_1 {m r : ℕ} (a : Fin m → Fin r) (j : Fin r) : ℕ := (List.ofFn a).count j

theorem period_series_relation {m r : ℕ} (a : Fin m → Fin r) (j : Fin r) : count_1 a j ≤ m := by
  unfold count_1
  exact List.count_le_length.trans (le_of_eq (List.length_ofFn))

theorem commute_of_derivation_bracket_zero {K : Type} [Field K] [CharZero K] {D₁ D₂ : Derivation ℚ K K} (h : ⁅D₁, D₂⁆ = 0) :
    Commute (D₁ : Module.End ℚ K) (D₂ : Module.End ℚ K) := by
  show (D₁ : Module.End ℚ K) * D₂ = D₂ * D₁
  refine LinearMap.ext fun x => ?_
  have := congrArg (fun D : Derivation ℚ K K => D x) h
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at this
  simpa [Module.End.mul_apply, sub_eq_zero] using this

theorem product_eq_of_equal_counts {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (wed_100 : ∀ a b, ⁅v a, v b⁆ = 0) {m m' : ℕ} (a : Fin m → Fin r) (a' : Fin m' → Fin r)
    (h : ∀ j, count_1 a j = count_1 a' j) : exists_eventual_affine_exponent (v ∘ a) = exists_eventual_affine_exponent (v ∘ a') := by
  have hp : (List.ofFn a).Perm (List.ofFn a') := List.perm_iff_count.2 h
  have e : ∀ {m : ℕ} (a : Fin m → Fin r),
      exists_eventual_affine_exponent (v ∘ a) = ((List.ofFn a).map fun c => (v c : Module.End ℚ K)).prod := by
    intro m a; rw [List.map_ofFn]; rfl
  rw [e, e]
  refine (hp.map _).prod_eq' (List.pairwise_of_forall_mem_list fun x hx y hy => ?_)
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨c', -, rfl⟩ := List.mem_map.1 hy
  exact commute_of_derivation_bracket_zero (wed_100 c c')

theorem valuation_aeval_eq_sum_support (values : ded_100) {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) {N : ℕ} (G : Fin N → X.K)
    (P : MvPolynomial (Fin N) X.κ) : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (X.ι (MvPolynomial.aeval G P)) =
      ∑ α ∈ P.support, 𝒮.𝔸.val i (X.ι (P.coeff α : X.K)) * ∏ n, 𝒮.𝔸.val i (X.ι (G n)) ^ α n := by
  classical
  obtain ⟨-, -, -, -, -, -, h_loc_21108, -⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  let w : Fin N ⊕ X.K → 𝒮.𝔸.L := Sum.elim (fun n => X.ι (G n)) X.ι
  let Φ : MvPolynomial (Fin N ⊕ X.K) ℤ :=
    ∑ α ∈ P.support, MvPolynomial.X (Sum.inr (P.coeff α : X.K)) * ∏ n, MvPolynomial.X (Sum.inl n) ^ α n
  have h2 : MvPolynomial.aeval G P = ∑ α ∈ P.support, (P.coeff α : X.K) * ∏ n, G n ^ α n := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  have h1 : MvPolynomial.aeval w Φ = X.ι (MvPolynomial.aeval G P) := by
    rw [h2]
    simp [Φ, w, map_sum, map_mul, map_prod, map_pow]
  filter_upwards [h_loc_21108 _ w Φ] with i hi
  rw [← h1, hi]
  simp [Φ, w]

theorem exists_common_number_field (values : ded_100) (𝒮 : SmoothHomogeneousPresentation) {ρ β : Type} [Fintype ρ] [Fintype β]
    (z : ρ → β → 𝒮.𝔸.L) (k : ℕ)
    (h : ∀ᶠ i in 𝒮.U, ∃ s : β → ℤ, s ≠ 0 ∧ (∀ e, ∑ b, (s b : ℚ) * 𝒮.𝔸.val i (z e b) = 0) ∧
      ∀ b, |(s b : ℝ)| ≤ Real.exp (k * 𝒮.J i)) :
    ∃ y : β → 𝒮.𝔸.L, y ≠ 0 ∧ (∀ᶠ i in 𝒮.U, ∀ w b, rational_place_norm w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) ∧
      ∀ e, ∑ b, y b * z e b = 0 := by
  classical
  obtain ⟨log_height_rat_cast_le_1, -, -, -, hinj, hsum, -, -⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  let P : ℕ → (β → ℤ) → Prop := fun i s => s ≠ 0 ∧ (∀ e, ∑ b, (s b : ℚ) * 𝒮.𝔸.val i (z e b) = 0) ∧
    ∀ b, |(s b : ℝ)| ≤ Real.exp (k * 𝒮.J i)
  let S : ℕ → β → ℤ := fun i => if hi : ∃ s, P i s then hi.choose else 0
  have hS : ∀ᶠ i in 𝒮.U, P i (S i) := h.mono fun i hi' => by
    have hi : ∃ s, P i s := hi'
    rw [show S i = hi.choose from dite_eq_left hi]
    exact hi.choose_spec
  have blo_104 : ∀ᶠ i in 𝒮.U, 0 ≤ 𝒮.J i := 𝒮.tendsto.eventually_ge_atTop 0
  have hy : ∀ b, ∃ y : 𝒮.𝔸.L, ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i y = S i b := fun b =>
    𝒮.𝔸.complete (fun i => (S i b : ℚ)) k (by
      filter_upwards [hS, blo_104] with i hi hJi
      have := height_le_of_log_house (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg k) hJi)) (hi.2.2 b)
      rwa [Real.log_exp] at this)
  choose y hy using hy
  have hy' : ∀ᶠ i in 𝒮.U, ∀ b, 𝒮.𝔸.val i (y b) = S i b := eventually_all.2 hy
  have house_zero_2 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := (log_height_rat_cast_le_1 0).mono fun i hi => by simpa using hi
  refine ⟨y, fun hy0 => ?_, ?_, fun e => ?_⟩
  · have : ∀ᶠ _ in (𝒮.U : Filter ℕ), False := by
      filter_upwards [hS, hy', house_zero_2] with i hi hyi h0
      apply hi.1
      funext b
      have := hyi b
      rw [hy0, Pi.zero_apply, h0] at this
      show S i b = 0
      exact_mod_cast this.symm
    exact this.exists.elim fun _ h => h
  · filter_upwards [hy', hS] with i hyi hi
    intro w b
    rw [hyi b]
    cases w with
    | none => simpa [rational_place_norm, bound] using hi.2.2 b
    | some q =>
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have := padicNorm.of_int (p := q) (S i b)
      simp only [rational_place_norm, bound, Option.elim]
      exact_mod_cast this
  · apply hinj
    filter_upwards [hsum β Finset.univ (fun b => y b * z e b), hy', hS, house_zero_2,
      eventually_all.2 fun b => 𝒮.𝔸.val_mul (y b) (z e b)] with i h1 h2 h3 h4 h5
    rw [h1.1, h4]
    simp_rw [h5, h2]
    exact h3.2.1 e

end w_arith.V.weighted_order_bound.MatrixImplicationChain.Siegel_1

namespace w_arith.V.weighted_order_bound.MatrixImplicationChain
open Module AbcStatement_1 Filter w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion w_arith.V.weighted_order_bound.is_surjective_mod_prime w_arith.V.weighted_order_bound.MatrixImplicationChain.Siegel_1

theorem polynomial_elimination_condition_holds_6 : number_field_extension_of_elimination := by
  intro values _ degree 𝒮 X r v t A hme_109 hcomm
  classical
  obtain ⟨N, C, G, hG⟩ := degree 𝒮 X r (r + 1) v t hme_109
  have h_loc_16021 : ∀ᶠ i in 𝒮.U, 0 ≤ 𝒮.J i := 𝒮.tendsto.eventually_ge_atTop 0
  choose cG combine_polynomial_atlases using fun n => 𝒮.𝔸.bounded (X.ι (G n))
  set prime_weight_condition_4 : ℝ := ∑ n, max 0 (cG n) with h_le_7729
  have h_le_4355 : 0 ≤ prime_weight_condition_4 := Finset.sum_nonneg fun n _ => le_max_left _ _
  have h_loc_23757 : ∀ᶠ i in 𝒮.U, ∀ n, ht (𝒮.𝔸.val i (X.ι (G n))) ≤ prime_weight_condition_4 * 𝒮.J i := by
    filter_upwards [eventually_all.2 combine_polynomial_atlases, h_loc_16021] with i hi hJi n
    refine (hi n).trans (mul_le_mul_of_nonneg_right ?_ hJi)
    exact (le_max_right 0 (cG n)).trans
      (Finset.single_le_sum (f := fun n => max 0 (cG n)) (fun n _ => le_max_left _ _) (Finset.mem_univ n))
  set D : ℕ := C * (1 + A) with hD
  set C' : ℝ := 2 + N * prime_weight_condition_4 * D with hC'
  have h_loc_24617 : 0 ≤ C' := by rw [hC']; positivity
  set c : ℕ := ⌈C' + 2⌉₊ with hc
  have h_loc_19548 : C' + 2 ≤ c := Nat.le_ceil _
  set k : ℕ := A ^ r * c + 1 with hk
  have val_151 : 1 ≤ k := Nat.le_add_left 1 _
  have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast val_151
  have hlt : (A * k) ^ r < k ^ (r + 1) := by
    have nor_101 : 2 ≤ c := by
      have : (2 : ℝ) ≤ c := by linarith
      exact_mod_cast this
    have h_loc_2316 : A ^ r < k := by rw [hk]; nlinarith [Nat.zero_le (A ^ r)]
    have h_le_3296 : 0 < k ^ r := pow_pos (by omega) r
    rw [mul_pow, pow_succ]
    nlinarith
  let x : (Fin r → Fin (A * k)) → (Fin (r + 1) → Fin k) → X.K := fun e b =>
    if h : ∃ p : Σ m : Fin (A * k), (Fin m → Fin r), ∀ j, count_1 p.2 j = e j then
      exists_eventual_affine_exponent (v ∘ h.choose.2) (exists_joint_modular_model t b) else 0
  have hx : ∀ m < A * k, ∀ a : Fin m → Fin r, ∃ e, ∀ b, exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model t b) = x e b := by
    intro m hm a
    let e : Fin r → Fin (A * k) := fun j => ⟨count_1 a j, (period_series_relation a j).trans_lt hm⟩
    have h : ∃ p : Σ m : Fin (A * k), (Fin m → Fin r), ∀ j, count_1 p.2 j = e j :=
      ⟨⟨⟨m, hm⟩, a⟩, fun j => rfl⟩
    refine ⟨e, fun b => ?_⟩
    have hxe : x e b = exists_eventual_affine_exponent (v ∘ h.choose.2) (exists_joint_modular_model t b) := by simp only [x, dite_eq_left h]
    rw [hxe, product_eq_of_equal_counts v hcomm a h.choose.2 fun j => (h.choose_spec j).symm]
  have hP : ∀ e b, ∃ P : MvPolynomial (Fin N) X.κ, P.totalDegree ≤ D * k ∧ MvPolynomial.aeval G P = x e b := by
    intro e b
    by_cases h : ∃ p : Σ m : Fin (A * k), (Fin m → Fin r), ∀ j, count_1 p.2 j = e j
    · obtain ⟨P, h_loc_13041, hPe⟩ := hG k h.choose.1 h.choose.2 b
      refine ⟨P, h_loc_13041.trans ?_, by rw [hPe]; simp only [x, dite_eq_left h]⟩
      have hm : (h.choose.1 : ℕ) < A * k := h.choose.1.2
      calc C * (k + h.choose.1) ≤ C * ((1 + A) * k) :=
            Nat.mul_le_mul_left C (by rw [add_mul, one_mul]; exact Nat.add_le_add_left hm.le k)
        _ = D * k := by rw [hD, mul_assoc]
    · exact ⟨0, by rw [MvPolynomial.totalDegree_zero]; exact Nat.zero_le _, by simp only [x, dite_eq_right h, map_zero]⟩
  choose P h_loc_13041 hPe using hP
  let T : ℕ := ∑ s : (Fin r → Fin (A * k)) × (Fin (r + 1) → Fin k), (P s.1 s.2).support.card
  let ε : ℝ := 1 / ((T : ℝ) + 1)
  have h_lt_1201 : 0 < ε := div_pos one_pos (Nat.cast_add_one_pos T)
  have h_loc_16179 : ∀ᶠ i in 𝒮.U, ∀ s : (Fin r → Fin (A * k)) × (Fin (r + 1) → Fin k), ∀ α ∈ (P s.1 s.2).support,
      ht (𝒮.𝔸.val i (X.ι ((P s.1 s.2).coeff α : X.K))) ≤ ε * 𝒮.J i :=
    eventually_all.2 fun s => (eventually_all_finset _).2 fun α _ =>
      (X.mem_iff _).1 ((P s.1 s.2).coeff α).2 ε h_lt_1201
  have h_loc_6459 : ∀ᶠ i in 𝒮.U, ∀ s : (Fin r → Fin (A * k)) × (Fin (r + 1) → Fin k),
      𝒮.𝔸.val i (X.ι (x s.1 s.2)) = ∑ α ∈ (P s.1 s.2).support,
        𝒮.𝔸.val i (X.ι ((P s.1 s.2).coeff α : X.K)) * ∏ n, 𝒮.𝔸.val i (X.ι (G n)) ^ α n :=
    eventually_all.2 fun s => by rw [← hPe s.1 s.2]; exact valuation_aeval_eq_sum_support values X G _
  have h_loc_24652 : ∀ᶠ i in 𝒮.U, (T : ℝ) + (r + 1) * Real.log k ≤ 𝒮.J i := 𝒮.tendsto.eventually_ge_atTop _
  have h_loc_25005 : ∀ e b, (P e b).support.card ≤ T := fun e b =>
    Finset.single_le_sum (f := fun s : (Fin r → Fin (A * k)) × (Fin (r + 1) → Fin k) => (P s.1 s.2).support.card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (e, b))
  have hme_100 : ∀ᶠ i in 𝒮.U, ∃ s : (Fin (r + 1) → Fin k) → ℤ, s ≠ 0 ∧
      (∀ e, ∑ b, (s b : ℚ) * 𝒮.𝔸.val i (X.ι (x e b)) = 0) ∧ ∀ b, |(s b : ℝ)| ≤ Real.exp (k * 𝒮.J i) := by
    filter_upwards [h_loc_16179, h_loc_6459, h_loc_23757, h_loc_16021, h_loc_24652] with i hci h_loc_18471 hgi hJi h_loc_13515
    have h_le_7928 : 0 ≤ ((r : ℝ) + 1) * Real.log k := mul_nonneg (by positivity) (Real.log_natCast_nonneg k)
    have h_loc_17646 : (T : ℝ) ≤ 𝒮.J i := by linarith
    obtain ⟨Q, hQ, h_le_1333⟩ := exists_clear_denominators (fun s : (Fin r → Fin (A * k)) × (Fin (r + 1) → Fin k) => (P s.1 s.2).support)
      (fun s α => 𝒮.𝔸.val i (X.ι ((P s.1 s.2).coeff α : X.K))) (fun n => 𝒮.𝔸.val i (X.ι (G n))) (D * k)
      (ε * 𝒮.J i) (prime_weight_condition_4 * 𝒮.J i)
      (fun s α hα n => (MvPolynomial.monomial_le_degreeOf n hα).trans
        ((MvPolynomial.degreeOf_le_totalDegree _ n).trans (h_loc_13041 s.1 s.2))) hci hgi
    have hbound : ∀ a T' : ℕ, a ≤ T' → (T' : ℝ) ≤ 𝒮.J i → ε = 1 / ((T' : ℝ) + 1) →
        (a : ℝ) * (Real.exp (((T' : ℝ) + 1) * (ε * 𝒮.J i)) * Real.exp (prime_weight_condition_4 * 𝒮.J i) ^ (N * (D * k))) ≤
          Real.exp (C' * k * 𝒮.J i) := by
      intro a T' h_loc_10277 h_loc_12744 h_loc_15521
      have pol_110 : (T' : ℝ) + 1 ≠ 0 := by positivity
      have h_loc_11264 : ((T' : ℝ) + 1) * (ε * 𝒮.J i) = 𝒮.J i := by rw [h_loc_15521]; field_simp
      have hcard : (a : ℝ) ≤ Real.exp (𝒮.J i) := by
        have : (a : ℝ) ≤ T' := by exact_mod_cast h_loc_10277
        linarith [Real.add_one_le_exp (𝒮.J i)]
      rw [h_loc_11264, ← Real.exp_nat_mul]
      calc (a : ℝ) * (Real.exp (𝒮.J i) * Real.exp (((N * (D * k) : ℕ) : ℝ) * (prime_weight_condition_4 * 𝒮.J i)))
          ≤ Real.exp (𝒮.J i) * (Real.exp (𝒮.J i) * Real.exp (((N * (D * k) : ℕ) : ℝ) * (prime_weight_condition_4 * 𝒮.J i))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = Real.exp ((2 + N * D * k * prime_weight_condition_4) * 𝒮.J i) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp (C' * k * 𝒮.J i) := by
            refine Real.exp_le_exp.2 ?_
            rw [hC']
            nlinarith [mul_nonneg (sub_nonneg.2 h_loc_23798) hJi]
    let M : Matrix (Fin r → Fin (A * k)) (Fin (r + 1) → Fin k) ℤ := fun e b => (h_le_1333 (e, b)).choose
    have h_loc_19620 : ∀ e b, (M e b : ℚ) = Q * 𝒮.𝔸.val i (X.ι (x e b)) := fun e b =>
      (h_le_1333 (e, b)).choose_spec.1.trans (congrArg (fun u => Q * u) (h_loc_18471 (e, b)).symm)
    have hMb : ∀ e b, |(M e b : ℝ)| ≤ Real.exp (C' * k * 𝒮.J i) := fun e b =>
      (h_le_1333 (e, b)).choose_spec.2.trans (hbound (P e b).support.card T (h_loc_25005 e b) h_loc_17646 rfl)
    have hsize : (((A * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + C' * k * 𝒮.J i) ≤
        (((k ^ (r + 1) : ℕ) : ℝ) - ((A * k) ^ r : ℕ)) * (k * 𝒮.J i) := by
      have h_cont_126 : (k : ℝ) = (A : ℝ) ^ r * c + 1 := by rw [hk]; push_cast; ring
      have weight_difference_bound : ((k : ℝ) ^ (r + 1) - ((A : ℝ) * k) ^ r) - ((A : ℝ) * k) ^ r * (C' + 1) =
          (k : ℝ) ^ r * ((A : ℝ) ^ r * (c - C' - 2) + 1) := by
        linear_combination ((k : ℝ) ^ r) * h_cont_126
      have h_loc_2874 : 0 ≤ (k : ℝ) ^ r * ((A : ℝ) ^ r * (c - C' - 2) + 1) := by
        have : 0 ≤ (c : ℝ) - C' - 2 := by linarith
        positivity
      have h_loc_12468 : 0 ≤ (k : ℝ) * 𝒮.J i := mul_nonneg (Nat.cast_nonneg k) hJi
      have hm0 : 0 ≤ ((A : ℝ) * k) ^ r := by positivity
      have h_le_8402 : ((r : ℝ) + 1) * Real.log k ≤ k * 𝒮.J i := by nlinarith
      have key : ((k : ℝ) ^ (r + 1) - ((A : ℝ) * k) ^ r) * (k * 𝒮.J i) =
          ((A : ℝ) * k) ^ r * (C' + 1) * (k * 𝒮.J i) + (k : ℝ) ^ r * ((A : ℝ) ^ r * (c - C' - 2) + 1) * (k * 𝒮.J i) := by
        linear_combination ((k : ℝ) * 𝒮.J i) * weight_difference_bound
      push_cast
      rw [Real.log_pow, key]
      push_cast
      nlinarith [mul_nonneg h_loc_2874 h_loc_12468, mul_le_mul_of_nonneg_left h_le_8402 hm0]
    have h_loc_4179 : Fintype.card (Fin r → Fin (A * k)) = (A * k) ^ r := by simp
    have h_le_910 : Fintype.card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
    obtain ⟨s, hs0, hMs, qua_113⟩ := exists_small_kernel_vector_2 M (C' * k * 𝒮.J i) (k * 𝒮.J i)
      (mul_nonneg (mul_nonneg h_loc_24617 (Nat.cast_nonneg k)) hJi) hMb
      (by rw [h_loc_4179, h_le_910]; exact hlt) (by rw [h_loc_4179, h_le_910]; exact hsize)
    refine ⟨s, hs0, fun e => ?_, qua_113⟩
    have h := congrFun hMs e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    have h' : Q * ∑ b, (s b : ℚ) * 𝒮.𝔸.val i (X.ι (x e b)) = 0 := by
      rw [Finset.mul_sum]
      have h0 : ∑ b, ((M e b * s b : ℤ) : ℚ) = 0 := by exact_mod_cast h
      rw [← h0]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      rw [h_loc_19620]
      ring
    exact (mul_eq_zero.1 h').resolve_left hQ
  obtain ⟨y, hy0, uniform_points_of_torsion_orbit_sum, h_loc_19086⟩ := exists_common_number_field values 𝒮 (fun e b => X.ι (x e b)) k hme_100
  refine ⟨k, y, hy0, uniform_points_of_torsion_orbit_sum, fun m hm a => ?_⟩
  obtain ⟨e, he⟩ := hx m hm a
  rw [show (∑ b, y b * X.ι (exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model t b))) = ∑ b, y b * X.ι (x e b) from
    Finset.sum_congr rfl fun b _ => by rw [he b]]
  exact h_loc_19086 e

end w_arith.V.weighted_order_bound.MatrixImplicationChain
