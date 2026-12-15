module
public import P.UltrafilterBoxFamily_M11172
public import P.MonicRootAbsoluteValueLe_M46418

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Finset MvPolynomial w_arith.V.EffectiveForm_1

namespace absolute_value_bound_of_growth_duality

section Bounds
variable {G G' : ℕ → ℕ}

theorem lt_prime_power_window (hG : Num_100 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem maj_100 (hG : Num_100 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_prime_power_window hG _).le

theorem add_le_iterate_succ_of_le_iterate_2 (hG : Num_100 G) (b n : ℕ) : b + n ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := lt_prime_power_window hG (G^[n] b)
    omega

theorem iterate_le_majorant (blo_104 : theta_locus_at 1 G G') (g : ℕ) {n : ℕ} (hn : n ≤ 99) : G^[n] g ≤ G' g := by
  have h2 : G^[n] g ≤ G^[G^[99] g] g :=
    maj_100 blo_104.1 g (by have := add_le_iterate_succ_of_le_iterate_2 blo_104.1 g 99; omega)
  have h3 : jump_1 G g ≤ G' g := by simpa using blo_104.2 g
  exact h2.trans h3

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : Alg_102 g y x) (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨exists_weighted_homogeneous_monic_relation, hsum⟩, exi_115⟩ := h
  exact ⟨H, hH, ⟨exists_weighted_homogeneous_monic_relation.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, exi_115⟩

theorem quot_of_size_mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ}
    (h : Quo_100 g w x) (hg : g ≤ g') : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := h
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans (Nat.pow_le_pow_right two_pos hg)⟩,
    ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, h0, he⟩

theorem nat_abs_le_height_pow (hG : Num_100 G) {g n D m : ℕ} (hn : n ≤ G g) (hD : D ≤ G g) (hm : m ≤ g) :
    n * (D + 1) ^ m + 1 ≤ G (G g) := by
  have hg : g ≤ G g := (lt_prime_power_window hG g).le
  have hpos : 1 ≤ (G g + 1) ^ g := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc n * (D + 1) ^ m + 1 ≤ G g * (G g + 1) ^ g + 1 := by
        gcongr
        omega
    _ ≤ (G g + 1) ^ (g + 1) := by rw [pow_succ]; nlinarith
    _ ≤ (G g + 2) ^ (G g + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G g) := hG.2 _

end Bounds

theorem support_card_le_of_total_degree_1 {R ι : Type} [CommSemiring R] [Fintype ι]
    {P : MvPolynomial ι R} {D : ℕ} (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  calc P.support.card ≤ (Fintype.piFinset fun _ : ι => range (D + 1)).card := by
        refine card_le_card_of_injOn (fun d i => d i) (fun d hd => ?_) fun d _ d' _ h_diff_20 => ?_
        · simp only [mem_coe, Fintype.mem_piFinset, mem_range]
          exact fun i => Nat.lt_succ_of_le ((le_degreeOf_of_mem_support i (mem_coe.mp hd)).trans
            ((degreeOf_le_totalDegree P i).trans h))
        · exact DFunLike.ext d d' (congrFun h_diff_20)
    _ = (D + 1) ^ Fintype.card ι := by simp

section Relation
variable {K ι : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K}

open Classical in
def polynomial_coefficient_set (W : Polynomial (MvPolynomial ι κ)) : Finset K :=
  (range W.natDegree).biUnion fun k => (W.coeff k).support.image fun d => ((W.coeff k).coeff d : K)

theorem coeff_mem_of_mem_support_1 {W : Polynomial (MvPolynomial ι κ)} {k : ℕ}
    {d : ι →₀ ℕ} (hk : k < W.natDegree) (hd : d ∈ (W.coeff k).support) :
    ((W.coeff k).coeff d : K) ∈ polynomial_coefficient_set W := by
  classical
  unfold polynomial_coefficient_set
  exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_image_of_mem _ hd⟩

theorem exists_coeff_of_mem {W : Polynomial (MvPolynomial ι κ)} {a : K}
    (ha : a ∈ polynomial_coefficient_set W) :
    ∃ k < W.natDegree, ∃ d, ((W.coeff k).coeff d : K) = a := by
  classical
  unfold polynomial_coefficient_set at ha
  simp only [mem_biUnion, mem_range, mem_image] at ha
  obtain ⟨k, hk, d, -, rfl⟩ := ha
  exact ⟨k, hk, d, rfl⟩

theorem specialization_mem {F : Type} [Field F] {y : ι → K} {ρ : K}
    {W : Polynomial (MvPolynomial ι κ)} (hW : W.Monic)
    (hρ : W.eval₂ (aeval y).toRingHom ρ = 0) (z : w_arith.V.FieldValuedPoint K F)
    (hSA : ∀ a ∈ polynomial_coefficient_set W, a ∈ z.A) (hy : ∀ i, y i ∈ z.A) (h_le_5125 : ρ ∈ z.A)
    (w : AbsoluteValue F ℝ) {μ ν : ℝ} {D : ℕ} (hμ : 1 ≤ μ) (hν : 1 ≤ ν) (hD : ∀ k, (W.coeff k).totalDegree ≤ D)
    (h_loc_23872 : ∀ a ∈ polynomial_coefficient_set W, w (z.val a) ≤ ν) (hwy : ∀ i, w (z.val (y i)) ≤ μ) :
    w (z.val ρ) ≤ ((∑ k ∈ range W.natDegree, (W.coeff k).support.card + 1 : ℕ) : ℝ) * (ν * μ ^ D) ∧
      (IsNonarchimedean w → w (z.val ρ) ≤ ν * μ ^ D) := by
  classical
  set n := W.natDegree
  have com_102 : ∀ (x : K) (hx : x ∈ z.A), z.val x = z.φ ⟨x, hx⟩ := fun x hx => by
    simp [w_arith.V.FieldValuedPoint.val, hx]
  have h_loc_24499 : ∀ k d, ((W.coeff k).coeff d : K) ∈ z.A := by
    intro k d
    by_cases hd : d ∈ (W.coeff k).support
    · rcases lt_or_ge k n with hk | hk
      · exact hSA _ (coeff_mem_of_mem_support_1 hk hd)
      rcases hk.eq_or_lt with h | h
      · rw [← h, hW.coeff_natDegree, coeff_one]
        split_ifs
        exacts [z.A.one_mem, z.A.zero_mem]
      · rw [W.coeff_eq_zero_of_natDegree_lt h]
        simp [z.A.zero_mem]
    · rw [notMem_support_iff.mp hd]
      exact z.A.zero_mem
  have hB : 1 ≤ ν * μ ^ D := one_le_mul_of_one_le_of_one_le hν (one_le_pow₀ hμ)
  have height_bound_prod : ∀ k, ∀ d ∈ (W.coeff k).support,
      w (∏ i ∈ d.support, z.φ ((⟨y i, hy i⟩ : z.A) ^ d i)) ≤ μ ^ D := by
    intro k d hd
    rw [map_prod w]
    calc ∏ i ∈ d.support, w (z.φ ((⟨y i, hy i⟩ : z.A) ^ d i)) ≤ ∏ i ∈ d.support, μ ^ d i := by
          refine Finset.prod_le_prod₀ (fun i _ => w.nonneg _) fun i _ => ?_
          rw [map_pow, w.map_pow, ← com_102]
          exact pow_le_pow_left₀ (w.nonneg _) (hwy i) _
      _ = μ ^ (∑ i ∈ d.support, d i) := prod_pow_eq_pow_sum _ _ _
      _ ≤ μ ^ D := pow_le_pow_right₀ hμ ((le_totalDegree hd).trans (hD k))
  have h_loc_5629 : ∀ k < n, ∀ d ∈ (W.coeff k).support,
      w (z.φ ((⟨_, h_loc_24499 k d⟩ : z.A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : z.A) ^ d i)) ≤ ν * μ ^ D := by
    intro k hk d hd
    rw [map_mul, w.map_mul, map_prod, ← com_102]
    exact mul_le_mul (h_loc_23872 _ (coeff_mem_of_mem_support_1 hk hd)) (height_bound_prod k d hd) (w.nonneg _) (by linarith)
  let b : ℕ → z.A := fun k => ∑ d ∈ (W.coeff k).support,
    (⟨_, h_loc_24499 k d⟩ : z.A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : z.A) ^ d i
  have hb : ∀ k, (b k : K) = aeval y (W.coeff k) := by
    intro k
    rw [aeval_def, eval₂_eq]
    push_cast [b]
    rfl
  have hbw : ∀ k < n, w (z.φ (b k)) ≤ (W.coeff k).support.card * (ν * μ ^ D) := by
    intro k hk
    rw [map_sum]
    refine (w.sum_le _ _).trans ((sum_le_sum fun d hd => h_loc_5629 k hk d hd).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  have h_loc_14617 : ρ ^ n + ∑ k ∈ range n, aeval y (W.coeff k) * ρ ^ k = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, hW.coeff_natDegree, map_one, one_mul,
      add_comm] at hρ
    exact hρ
  have h_loc_2859 : (⟨ρ, h_le_5125⟩ : z.A) ^ n + ∑ k ∈ range n, b k * (⟨ρ, h_le_5125⟩ : z.A) ^ k = 0 := by
    apply Subtype.val_injective
    push_cast
    rw [← h_loc_14617]
    simp only [hb]
  have h_loc_21327 : z.val ρ ^ n + ∑ k ∈ range n, z.φ (b k) * z.val ρ ^ k = 0 := by
    rw [com_102 ρ h_le_5125]
    simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using congrArg z.φ h_loc_2859
  have hs : (0 : ℝ) ≤ ∑ k ∈ range n, ((W.coeff k).support.card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨(w_arith.V.FieldExtensionData.monic_root_absolute_value_le w n _ _ h_loc_21327).trans (max_le ?_ ?_), fun hw =>
    w_arith.V.FieldExtensionData.root_le_product_coefficient_max w hw n _ _ hB (fun k hk => ?_) h_loc_21327⟩
  · push_cast
    nlinarith
  · push_cast
    rw [add_mul, one_mul, sum_mul]
    have := sum_le_sum fun k hk => hbw k (mem_range.mp hk)
    linarith
  · rw [map_sum]
    exact w_arith.V.FieldExtensionData.nonarchimedean_sum_le_of_forall_le_2 hw _ _ (by linarith)
      (h_loc_5629 k (mem_range.mp hk))

end Relation

end absolute_value_bound_of_growth_duality

open absolute_value_bound_of_growth_duality in
theorem absolute_value_condition_holds_9 : absolute_value_bound_of_growth_duality := by
  classical
  intro G G' blo_104 hT E g γ ι _ _ c y f hc hy hf hO F _ z hz w μ ν hμ hν hwy hwc
  have hG := blo_104.1
  have h_loc_23921 : Pol_100.EquivariantRadialContraction G := hT.1
  have hg1 : G g ≤ G' g := by simpa using iterate_le_majorant blo_104 g (n := 1) (by norm_num)
  have hg0 : g ≤ G' g := (lt_prime_power_window hG g).le.trans hg1
  have hg2 : G (G g) ≤ G' g := by simpa using iterate_le_majorant blo_104 g (n := 2) (by norm_num)
  set A := Algebra.adjoin (gen c) (Set.range y) with hA
  have hmem : f ∈ (⨅ V : {V : ValuationSubring E.K // (A : Set E.K) ⊆ V.toSubring}, V.1.toSubring) := by
    refine Subring.mem_iInf.2 fun V => ?_
    refine hO V.1 (fun a ha => V.2 ?_) fun i => V.2 (Algebra.subset_adjoin ⟨i, rfl⟩)
    exact A.algebraMap_mem (⟨a, ha⟩ : gen c)
  rw [iInf_valuationSubring_superset] at hmem
  have nonvanishing_on_closed_ball_of_frequently : IsIntegral (Subring.closure (A : Set E.K)) f := (mem_integralClosure_iff _ _).1 hmem
  have hint : IsIntegral A f := by
    have hle : Subring.closure (A : Set E.K) ≤ A.toSubring := Subring.closure_le.2 fun x hx => hx
    exact IsIntegral.map_of_comp_eq (Subring.inclusion hle) (RingHom.id E.K) (by ext; rfl) nonvanishing_on_closed_ball_of_frequently
  obtain ⟨W, hW, exists_weighted_homogeneous_monic_relation, hcoeff, h_loc_18103⟩ := h_loc_23921.2.2.2.2.2.2.2.2.2.2.1 E g γ ι c y f hc hy hf hint
  have h_le_7478 : g ≤ G g := (lt_prime_power_window hG g).le
  have combine_polynomial_atlases : E.Inv_100 (G g) c := ⟨hc.1.trans h_le_7478, hc.2.1.trans h_le_7478, fun l => alg_111 (hc.2.2 l) h_le_7478⟩
  have h_mem_940 : ∀ x, Alg_102 (G' g) E.y x → x ∈ z.A := fun x hx => (hz x hx).1
  have hSA : ∀ a ∈ polynomial_coefficient_set W, a ∈ z.A := by
    intro a ha
    obtain ⟨k, -, d, rfl⟩ := exists_coeff_of_mem ha
    exact h_mem_940 _ (alg_111 ((hcoeff k).2 d) hg1)
  have h_loc_23872 : ∀ a ∈ polynomial_coefficient_set W, w (z.val a) ≤ ν := by
    intro a ha
    obtain ⟨k, -, d, rfl⟩ := exists_coeff_of_mem ha
    exact hwc _ (quot_of_size_mono (h_loc_23921.2.2.2.2.1 E (G g) γ c _ combine_polynomial_atlases ((hcoeff k).2 d) ((W.coeff k).coeff d).2) hg2)
      (h_mem_940 _ (alg_111 ((hcoeff k).2 d) hg1))
  have hyA : ∀ i, y i ∈ z.A := fun i => h_mem_940 _ (alg_111 (hy.2.2 i) hg0)
  have hfA : f ∈ z.A := h_mem_940 _ (alg_111 hf hg0)
  obtain ⟨h1, h2⟩ := specialization_mem hW h_loc_18103 z hSA hyA hfA w hμ hν (fun k => (hcoeff k).1) h_loc_23872 hwy
  have h_le_1261 : ∑ k ∈ range W.natDegree, (W.coeff k).support.card + 1 ≤ G' g := by
    refine le_trans ?_ ((nat_abs_le_height_pow hG exists_weighted_homogeneous_monic_relation le_rfl hy.2.1).trans hg2)
    gcongr
    refine (sum_le_sum fun k _ => support_card_le_of_total_degree_1 (hcoeff k).1).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
  have ten_101 : μ ^ G g ≤ μ ^ G' g := pow_le_pow_right₀ hμ hg1
  have h_loc_5653 : 0 ≤ ν := by linarith
  have hB : 0 ≤ ν * μ ^ G g := mul_nonneg h_loc_5653 (pow_nonneg (by linarith) _)
  refine ⟨h1.trans (le_trans (mul_le_mul (Nat.cast_le.2 h_le_1261) (mul_le_mul_of_nonneg_left ten_101 h_loc_5653) hB
    (Nat.cast_nonneg _)) (le_of_eq (by ring))), fun hw => (h2 hw).trans (mul_le_mul_of_nonneg_left ten_101 h_loc_5653)⟩

end Corollaries_1.LogCotangent_1
