import P.ExistsBoundedReductionOfLocalBounds_M77307
import P.CompletionLimitOfLieRelations_M11076
import P.RootCorootSpan_M64872

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation finite_scale_index.L
section
variable {n l : ℕ} [hl : Fact l.Prime] {γ : transform_compatible n ℚ_[l]}
theorem identity_radius_one : matrix_radius_condition 1 (1 : transform_compatible n ℚ_[l]) := fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp
theorem matrix_radius_condition.add {r : ℝ} {A B : transform_compatible n ℚ_[l]} (h : matrix_radius_condition r A) (h' : matrix_radius_condition r B) : matrix_radius_condition r (A + B) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem matrix_radius_condition.int {r : ℝ} (h : matrix_radius_condition r (γ - 1)) (r1 : r ≤ 1) : matrix_radius_condition 1 γ := sub_add_cancel γ 1 ▸ matrix_radius_condition.add (fun i j => (h i j).trans r1) identity_radius_one
theorem matrix_radius_condition.matrix_radius_pow_sub_one {r : ℝ} (h : matrix_radius_condition r (γ - 1)) (tendsto_inv_pow_at_top_zero : 0 ≤ r) (r1 : r ≤ 1) (k : ℕ) : matrix_radius_condition r (γ ^ k - 1) := by
  induction k with
  | zero => exact fun i j => by simpa using tendsto_inv_pow_at_top_zero
  | succ k ih =>
    rw [show γ ^ (k + 1) - 1 = γ * (γ ^ k - 1) + (γ - 1) by rw [pow_succ']; noncomm_ring]
    exact (one_mul r ▸ (h.int r1).mul ih one_pos.le tendsto_inv_pow_at_top_zero).add h
theorem exists_iterate_stable_prime_subset {r : ℝ} (h : matrix_radius_condition r (γ - 1)) (tendsto_inv_pow_at_top_zero : 0 ≤ r) (r1 : r ≤ 1) (m : ℕ) : matrix_radius_condition (r * r) (γ ^ m - 1 - (m : ℚ_[l]) • (γ - 1)) ∧
    matrix_radius_condition (r * r) (∑ i ∈ Finset.range m, γ ^ i - (m : ℚ_[l]) • 1 - (m.choose 2 : ℚ_[l]) • (γ - 1)) := by
  induction m with
  | zero => exact ⟨fun i j => by simpa using mul_nonneg tendsto_inv_pow_at_top_zero tendsto_inv_pow_at_top_zero, fun i j => by simpa using mul_nonneg tendsto_inv_pow_at_top_zero tendsto_inv_pow_at_top_zero⟩
  | succ m ih =>
    constructor
    · rw [show γ ^ (m + 1) - 1 - ((m + 1 : ℕ) : ℚ_[l]) • (γ - 1) = (γ ^ m - 1 - (m : ℚ_[l]) • (γ - 1)) + (γ ^ m - 1) * (γ - 1) by
        rw [pow_succ, Nat.cast_succ, add_smul, one_smul, sub_mul, mul_sub, mul_one, one_mul]; abel]
      exact ih.1.add ((h.matrix_radius_pow_sub_one tendsto_inv_pow_at_top_zero r1 m).mul h tendsto_inv_pow_at_top_zero tendsto_inv_pow_at_top_zero)
    · convert ih.2.add ih.1 using 1
      rw [Finset.sum_range_succ, Nat.choose_succ_succ' m 1, Nat.choose_one_right, Nat.cast_succ, Nat.cast_add, add_smul, add_smul,
        one_smul]
      abel
theorem eq_zero_of_geometric_sum_mul_vec (h2 : 2 < l) (h : matrix_radius_condition ‖(l : ℚ_[l])‖ (γ - 1)) {m : ℕ} (hm : m.Prime) {v : complex_coordinate_condition n ℚ_[l]}
    (e : (∑ i ∈ Finset.range m, γ ^ i) *ᵥ v = 0) : v = 0 := by
  have r1 : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have m0 : 0 < ‖(m : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hm.ne_zero)
  obtain ⟨a, b⟩ : ‖(l : ℚ_[l])‖ ≤ ‖(m : ℚ_[l])‖ ∧ ‖(m.choose 2 : ℚ_[l])‖ ≤ ‖(m : ℚ_[l])‖ := by
    by_cases c : m = l
    · subst c
      obtain ⟨k, hk⟩ := hm.dvd_choose_self two_ne_zero h2
      rw [hk, Nat.cast_mul, norm_mul]
      exact ⟨le_rfl, mul_le_of_le_one_right m0.le (IsUltrametricDist.norm_natCast_le_one _ k)⟩
    · rw [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hl.out hm).2 (Ne.symm c))]
      exact ⟨r1.le, IsUltrametricDist.norm_natCast_le_one _ _⟩
  have := (matrix_radius_condition.add (r := ‖(m : ℚ_[l])‖ * ‖(l : ℚ_[l])‖) (fun i j => ((exists_iterate_stable_prime_subset h (norm_nonneg _) r1.le m).2 i j).trans
    (mul_le_mul_of_nonneg_right a (norm_nonneg _))) fun i j => (h.smul (m.choose 2 : ℚ_[l]) i j).trans
      (mul_le_mul_of_nonneg_right b (norm_nonneg _))).exi_110 (by positivity) v
  rw [sub_add_cancel, sub_mulVec, e, zero_sub, norm_neg, smul_mulVec, one_mulVec, norm_smul, mul_assoc,
    mul_le_mul_iff_right₀ m0] at this
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])
theorem fixed_of_pow_fixed_near_one (h2 : 2 < l) {m : ℕ} (h0 : 0 < m) : ∀ {γ : transform_compatible n ℚ_[l]}, matrix_radius_condition ‖(l : ℚ_[l])‖ (γ - 1) → ∀ {v}, γ ^ m *ᵥ v = v → γ *ᵥ v = v := by
  induction m using induction_on_primes with
  | zero => omega
  | one => exact fun _ _ e => by rwa [pow_one] at e
  | prime_mul q m hq ih =>
    refine fun {γ} h v e => ih (Nat.pos_of_mul_pos_left h0) h (sub_eq_zero.1 (eq_zero_of_geometric_sum_mul_vec h2
      (h.matrix_radius_pow_sub_one (norm_nonneg _) Padic.norm_p_lt_one.le m) hq ?_))
    rw [show γ ^ m *ᵥ v - v = (γ ^ m - 1) *ᵥ v by rw [sub_mulVec, one_mulVec], mulVec_mulVec, geom_sum_mul, ← pow_mul, mul_comm m,
      sub_mulVec, e, one_mulVec, sub_self]
theorem level_presentation_criterion (U : RootCorootAxioms n) {a : complex_coordinate_condition n ℚ_[l]} (h : a ∈ root_coroot_span ℚ_[l] U) : ∃ N : ℕ, 0 < N ∧ ∀ ε > 0, ∃ b : complex_coordinate_condition n ℤ, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b ∈ U ∧
    ‖(N : ℚ_[l]) • a - le_iterate_succ_of_le_cube ℚ_[l] (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b)‖ ≤ ε := by
  have bounded_complexity_polynomial_locus : ∀ (k : ℤ) (b : complex_coordinate_condition n ℤ), prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (k • b) = (k : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b ∧ le_iterate_succ_of_le_cube ℚ_[l] (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (k • b)) = (k : ℚ_[l]) • le_iterate_succ_of_le_cube ℚ_[l] (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) := fun k b =>
    ⟨funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero], funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, le_iterate_succ_of_le_cube]⟩
  have n1 : ∀ (c : ℚ_[l]) (v : complex_coordinate_condition n ℚ_[l]) ε, ‖c‖ ≤ 1 → ‖v‖ ≤ ε → ‖c • v‖ ≤ ε := fun c v ε a b =>
    (norm_smul c v).trans_le ((mul_le_of_le_one_left (norm_nonneg _) a).trans b)
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨d, A, -, d0, e, -⟩ := fib_100.exists_common_denominator_pair x x
    refine ⟨d, d0, fun ε h => ⟨A, e ▸ U.smul_mem _ hx, (norm_eq_zero.2 (sub_eq_zero.2 (funext fun i => ?_))).trans_le h.le⟩⟩
    simp [e, le_iterate_succ_of_le_cube]
  | zero => exact ⟨1, one_pos, fun ε h => ⟨0, fib_100.aeval_complex_zero_iff ▸ U.zero_mem, (norm_eq_zero.2 (funext fun i => by simp [le_iterate_succ_of_le_cube, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero])).trans_le h.le⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, a, b⟩ := hx
    obtain ⟨N', a', b'⟩ := hy
    refine ⟨N * N', Nat.mul_pos a a', fun ε h => ?_⟩
    obtain ⟨z, c, d⟩ := b ε h
    obtain ⟨z', c', d'⟩ := b' ε h
    refine ⟨(N' : ℤ) • z + (N : ℤ) • z', ?_, le_of_eq_of_le (congrArg norm (funext fun i => ?_))
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (n1 N' _ ε (IsUltrametricDist.norm_natCast_le_one _ _) d)
        (n1 N _ ε (IsUltrametricDist.norm_natCast_le_one _ _) d')))⟩
    · convert U.add_mem (U.smul_mem N' c) (U.smul_mem N c') using 1
      exact funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
    · simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, le_iterate_succ_of_le_cube]
      ring
  | smul c x _ hx =>
    obtain ⟨N, a, b⟩ := hx
    obtain ⟨m, hm⟩ := small l ‖c‖
    rw [← norm_mul] at hm
    refine ⟨l ^ m * N, Nat.mul_pos (pow_pos hl.out.pos m) a, fun ε h => ?_⟩
    obtain ⟨z, c', d⟩ := b ε h
    obtain ⟨k, hk⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨_, hm⟩ : ℤ_[l]) h
    refine ⟨k • z, (bounded_complexity_polynomial_locus k z).1 ▸ U.smul_mem _ c', le_of_eq_of_le (congrArg norm ?_) ((IsUltrametricDist.norm_add_le_max _
      ((((l ^ m : ℕ) : ℚ_[l]) * c - k) • le_iterate_succ_of_le_cube ℚ_[l] (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z))).trans (max_le (n1 _ _ ε hm d) ((norm_smul _ _).trans_le
        ((mul_le_of_le_one_right (norm_nonneg _) ((pi_norm_le_iff_of_nonneg one_pos.le).2 fun i => ?_)).trans
          ((dist_eq_norm _ _).symm.trans_le hk.le)))))⟩
    · rw [(bounded_complexity_polynomial_locus k z).2, Nat.cast_mul]
      module
    · simpa [le_iterate_succ_of_le_cube, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero] using IsUltrametricDist.norm_intCast_le_one ℚ_[l] (z i)
theorem eval_eq_zero_iff_dvd {b : complex_coordinate_condition n ℤ} {j : ℕ} : (∀ i, (l : ℤ) ^ j ∣ b i) ↔ ‖le_iterate_succ_of_le_cube ℚ_[l] (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b)‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by
  rw [pi_norm_le_iff_of_nonneg (by positivity), Padic.norm_p, inv_pow, ← _root_.zpow_natCast, ← _root_.zpow_neg]
  exact forall_congr' fun i => by simpa [le_iterate_succ_of_le_cube, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero] using (Padic.norm_int_le_pow_iff_dvd (b i) j).symm
theorem jacobian_power_relation_specialization {v : complex_coordinate_condition n ℚ_[l]} {r : ℝ} (h : ∀ j : ℕ, ‖v‖ ≤ r * ‖(l : ℚ_[l])‖ ^ j) : v = 0 := norm_le_zero_iff.1
  (ge_of_tendsto' (mul_zero r ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one).const_mul r) h)
theorem padic_ad_radius_bound (Lt : IntegralLieBracket n) (x : complex_coordinate_condition n ℚ_[l]) : matrix_radius_condition ‖x‖ (ad Lt _ x) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => (norm_mul _ _).trans_le
    ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (norm_le_pi_norm x k))
end
section
variable {n : ℕ} {F : Type} [Field F] [CharZero F] {Lt : IntegralLieBracket n}
theorem map_sub_one_rev {R S : Type} [Ring R] [Ring S] (f : R →+* S) (x : R) : f x - 1 = f (x - 1) := by rw [map_sub, map_one]
theorem cast_mul_vec_1 (α : transform_compatible n ℚ) (x : complex_coordinate_condition n ℚ) : α.map Rat.cast *ᵥ le_iterate_succ_of_le_cube F x = le_iterate_succ_of_le_cube F (α *ᵥ x) :=
  funext fun i => (RingHom.map_mulVec (Rat.castHom F) α x i).symm
theorem ad_rat_cast_1 (t : complex_coordinate_condition n ℚ) : ad Lt F (le_iterate_succ_of_le_cube F t) = (ad Lt ℚ t).map Rat.cast := Matrix.ext fun i j => by
  simp [ad, le_iterate_succ_of_le_cube, Matrix.sum_apply]
theorem coordinate_extension_injective {x y : complex_coordinate_condition n ℚ} (h : le_iterate_succ_of_le_cube F x = le_iterate_succ_of_le_cube F y) : x = y := funext fun i => Rat.cast_injective (congrFun h i)
theorem iterate_map_zero_1 : le_iterate_succ_of_le_cube F (0 : complex_coordinate_condition n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem mem_root_coroot_span {U : RootCorootAxioms n} {x : complex_coordinate_condition n ℚ} (h : x ∈ U) : le_iterate_succ_of_le_cube F x ∈ root_coroot_span F U := Submodule.subset_span ⟨x, h, rfl⟩
theorem linear_map_comp_mul_vec (φ : F →ₗ[ℚ] ℚ) (α : transform_compatible n ℚ) (y : complex_coordinate_condition n F) : α *ᵥ (φ ∘ y) = φ ∘ (α.map Rat.cast *ᵥ y) := funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem maps_root_coroot_span_into {U : RootCorootAxioms n} {W : Submodule F (complex_coordinate_condition n F)} (A : transform_compatible n F) (h : ∀ x ∈ U, A *ᵥ le_iterate_succ_of_le_cube F x ∈ W) : ∀ x ∈ root_coroot_span F U, A *ᵥ x ∈ W :=
  (Submodule.span_le (p := W.comap A.mulVecLin)).2 (by rintro _ ⟨x, a, rfl⟩; exact h x a)
theorem mul_vec_eq_zero_of_rat_kernel_le {α β : transform_compatible n ℚ} (h : ∀ x, α *ᵥ x = 0 → β *ᵥ x = 0) {y : complex_coordinate_condition n F} (e : α.map Rat.cast *ᵥ y = 0) :
    β.map Rat.cast *ᵥ y = 0 := maps_root_coroot_span_into (W := ⊥) (U := LinearMap.ker α.mulVecLin) _
  (fun x a => show _ = 0 by rw [cast_mul_vec_1, h x a, iterate_map_zero_1]) y (mem_rat_span_iff_forall_linear.2 fun φ => show α *ᵥ _ = 0 by
    rw [linear_map_comp_mul_vec, e]; exact funext fun _ => map_zero φ)
omit [CharZero F] in
theorem mul_vec_mem_of_mem_adjoin_1 {A B : transform_compatible n F} {W : Submodule F (complex_coordinate_condition n F)} (h : ∀ x ∈ W, A *ᵥ x ∈ W) (b : B ∈ Algebra.adjoin F {A}) :
    ∀ x ∈ W, B *ᵥ x ∈ W := by
  induction b using Algebra.adjoin_induction with
  | mem z hz => exact Set.mem_singleton_iff.1 hz ▸ h
  | algebraMap r => exact fun x a => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact W.smul_mem r a
  | add x y _ _ hx hy => exact fun z a => add_mulVec x y z ▸ W.add_mem (hx z a) (hy z a)
  | mul x y _ _ hx hy => exact fun z a => mulVec_mulVec z x y ▸ hx _ (hy z a)
omit [CharZero F] in
theorem exists_uniform_stabilizer_power {A : transform_compatible n F} {v : complex_coordinate_condition n F} (h : A *ᵥ v = v) (k : ℕ) : A ^ k *ᵥ v = v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, ih]
omit [CharZero F] in
theorem exists_power_with_fixed_space_control {A B : transform_compatible n F} (c : Commute A B) (h1 : ∀ k, 0 < k → ∀ v, B ^ k *ᵥ v = v → (B - 1) *ᵥ v = 0)
    (h2 : ∀ v, (B - 1) *ᵥ (B - 1) *ᵥ v = 0 → (B - 1) *ᵥ v = 0) :
    ∃ i ≤ n, ∀ k, 0 < k → ∀ v, (A * B ^ i) ^ k *ᵥ v = v → B *ᵥ v = v := by
  by_contra! h
  choose! k com_109 v v1 v2 using h
  obtain ⟨K, K0, hK⟩ : ∃ K, 0 < K ∧ ∀ i ≤ n, k i ∣ K := ⟨∏ i ∈ Finset.range (n + 1), k i,
    Finset.prod_pos fun i a => com_109 i (Finset.mem_range_succ_iff.1 a), fun i a => Finset.dvd_prod_of_mem _ (Finset.mem_range_succ_iff.2 a)⟩
  let T := fun i => (A * B ^ i) ^ K
  have c1 : ∀ i, Commute B (T i) := fun i => (c.symm.mul_right ((Commute.refl B).pow_right i)).pow_right K
  have c2 : ∀ i j, Commute (T i) (T j) := fun i j => ((((Commute.refl A).mul_right (c.pow_right j)).pow_right K).mul_left
    ((c1 j).pow_left i)).pow_left K
  have ope_100 : ∀ {X Y : transform_compatible n F}, Commute X Y → ∀ v, X *ᵥ Y *ᵥ v = Y *ᵥ X *ᵥ v := fun c v => by rw [mulVec_mulVec, c.eq, mulVec_mulVec]
  have curve_point_vanishing_of_fiber_hypotheses : ∀ i, Commute (B - 1) (T i) := fun i => (c1 i).sub_left (.one_left _)
  have key : ∀ (s : Finset (Fin (n + 1))) (w : Fin (n + 1) → complex_coordinate_condition n F), (∀ i : Fin (n + 1), T i *ᵥ w i = w i ∨ i.1 ∉ s.image Fin.val) →
      ∑ i ∈ s, (B - 1) *ᵥ w i = 0 → ∀ i ∈ s, (B - 1) *ᵥ w i = 0 := fun s => by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert j s lt ih =>
      intro w f z
      have f' : ∀ i ∈ insert j s, T i *ᵥ w i = w i := fun i a => (f i).resolve_right (not_not.2 (Finset.mem_image_of_mem _ a))
      have off_diagonal_entry_eq_zero : j ∉ s := fun a => (lt j a).false
      rw [Finset.sum_insert off_diagonal_entry_eq_zero] at z
      have t : ∀ i ∈ s, (B - 1) *ᵥ w i = 0 := fun i a => by
        have := ih (fun i => T j *ᵥ w i - w i) (fun i => or_iff_not_imp_right.2 fun b => by
          obtain ⟨i', b, e⟩ := Finset.mem_image.1 (not_not.1 b)
          rw [mulVec_sub, ope_100 (c2 i j), f' i (Finset.mem_insert_of_mem (Fin.ext e ▸ b))]) (by
          simp only [mulVec_sub, ope_100 (curve_point_vanishing_of_fiber_hypotheses j), Finset.sum_sub_distrib, ← mulVec_sum, eq_neg_of_add_eq_zero_right z]
          rw [mulVec_neg, ← ope_100 (curve_point_vanishing_of_fiber_hypotheses j), f' j (Finset.mem_insert_self _ _), sub_self]) i a
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show i.1 < j.1 from lt i a)
        refine h2 _ (h1 ((d + 1) * K) (by positivity) _ ?_)
        rw [mulVec_sub, sub_eq_zero, show T j = B ^ ((d + 1) * K) * T i by
          rw [← (c1 i).pow_left _ |>.symm.eq, pow_mul, ← ((c.pow_right _).mul_left ((Commute.refl B).pow_pow _ _)).mul_pow,
            Matrix.mul_assoc, ← pow_add, ← add_assoc, ← hd], ← mulVec_mulVec, f' i (Finset.mem_insert_of_mem a)] at this
        rw [ope_100 (((Commute.refl B).sub_right (.one_right B)).pow_left _), this]
      rw [Finset.sum_eq_zero t, add_zero] at z
      exact Finset.forall_mem_insert _ _ _ |>.2 ⟨z, t⟩
  have li : LinearIndependent F fun i : Fin (n + 1) => (B - 1) *ᵥ v i := linearIndependent_iff'.2 fun s g z i a => by
    have := key s (fun i => g i • v i) (fun i => .inl (by
      obtain ⟨r, hr⟩ := hK i i.is_le
      simp only [T]
      rw [mulVec_smul, hr, pow_mul, exists_uniform_stabilizer_power (v1 i i.is_le)])) (by simpa only [mulVec_smul] using z) i a
    rw [mulVec_smul, sub_mulVec, one_mulVec] at this
    exact (smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (v2 i i.is_le))
  simpa using li.fintype_card_le_finrank
end
section
variable {p n : ℕ} [hp : Fact p.Prime] {u : ℕ → transform_compatible n ℤ} {γ : transform_compatible n (EventuallyRingHom p)}
omit hp in
theorem eval_matrix_mul_vec (q : prime_matrix_type p) (a : transform_compatible n (EventuallyRingHom p)) (v : complex_coordinate_condition n (EventuallyRingHom p)) : (fun i => (a *ᵥ v) i q) = eval_polynomial_substitution q a *ᵥ fun i => v i q :=
  funext (RingHom.map_mulVec (Pi.evalRingHom (fun q : prime_matrix_type p => ℚ_[q.1.1]) q) a v)
omit hp in
theorem polynomial_pow_fix_iff_mul_vec_zero {a : transform_compatible n (EventuallyRingHom p)} {x y : complex_coordinate_condition n ℚ} : a *ᵥ isa_101 p x = isa_101 p y ↔ ∀ q, eval_polynomial_substitution q a *ᵥ le_iterate_succ_of_le_cube _ x = le_iterate_succ_of_le_cube _ y :=
  ⟨fun h q => (eval_matrix_mul_vec q a _).symm.trans (by rw [h]), fun h => funext fun i => funext fun q =>
    (congrFun (eval_matrix_mul_vec q a (isa_101 p x)) i).trans (congrFun (h q) i)⟩
theorem padic_norm_le_prime_pow (root_system_element : TwoPointTestFunction u γ) (q : prime_matrix_type p) (j : ℕ) (a : complex_coordinate_condition n ℤ) :
    ‖le_iterate_succ_of_le_cube ℚ_[q.1.1] (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (u (q.1.1 ^ j) *ᵥ a)) - eval_polynomial_substitution q γ *ᵥ le_iterate_succ_of_le_cube _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)‖ ≤ ‖(q.1.1 : ℚ_[q.1.1])‖ ^ j := by
  have := (cartier_iff_substitution_radius.1 (valuation_condition_iff_cartier_1.1 (root_system_element _ (pow_pos q.1.2.pos j) (K.eventually_distance_bound_of_rationality hp.out q j)) q)).exi_110 (norm_nonneg _) (le_iterate_succ_of_le_cube _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a))
  rw [map_sub, sub_mulVec, Nat.cast_pow, norm_pow] at this
  rw [fib_100.int_mul_vec_cast_rat, ← cast_mul_vec_1]
  exact this.trans (mul_le_of_le_one_right (by positivity) (by simpa using (eval_eq_zero_iff_dvd (l := q.1.1) (b := a) (j := 0)).1 (by simp)))
omit hp in
theorem integer_vector_cast_relation {F : Type} [Field F] [CharZero F] (a b : complex_coordinate_condition n ℤ) : le_iterate_succ_of_le_cube F (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a - b)) = le_iterate_succ_of_le_cube F (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) - le_iterate_succ_of_le_cube F (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) :=
  funext fun i => by simp [le_iterate_succ_of_le_cube, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
theorem mul_vec_mem_root_coroot_span {U : RootCorootAxioms n} (c : FinitePrefixPermutation u U U) (root_system_element : TwoPointTestFunction u γ) (q : prime_matrix_type p) : ∀ x ∈ root_coroot_span _ U, eval_polynomial_substitution q γ *ᵥ x ∈ root_coroot_span _ U :=
  maps_root_coroot_span_into _ fun x hx => by
    obtain ⟨d, A, -, d0, e, -⟩ := fib_100.exists_common_denominator_pair x x
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ_[q.1.1]) ≠ 0), ← mulVec_smul,
      show (d : ℚ_[q.1.1]) • le_iterate_succ_of_le_cube _ x = le_iterate_succ_of_le_cube _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A) from funext fun i => by simp [e, le_iterate_succ_of_le_cube]]
    refine (root_coroot_span ℚ_[q.1.1] U).closed_of_finiteDimensional.closure_subset (Metric.mem_closure_iff.2 fun ε h => ?_)
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one h (Padic.norm_p_lt_one (p := q.1.1))
    obtain ⟨b, evr_100, blm_100⟩ := c _ (pow_pos q.1.2.pos j) A (e ▸ U.smul_mem _ hx)
    have := eval_eq_zero_iff_dvd.1 fun i => Nat.cast_pow (α := ℤ) q.1.1 j ▸ blm_100 i
    rw [integer_vector_cast_relation, ← dist_eq_norm] at this
    exact ⟨_, mem_root_coroot_span evr_100, ((IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le
      ((dist_eq_norm' _ _).trans_le (padic_norm_le_prime_pow root_system_element q j A)) this)).trans_lt hj⟩
theorem substitution_sub_one_radius (root_system_element : TwoPointTestFunction u γ) (q : prime_matrix_type p) (h : ConjugatePeriodLattice q.1.1 (u q.1.1) 1) : matrix_radius_condition ‖(q.1.1 : ℚ_[q.1.1])‖ (eval_polynomial_substitution q γ - 1) := by
  choose k hk using h
  have := (valuation_condition_iff_cartier_1.1 (root_system_element _ q.1.2.pos (pow_one q.1.1 ▸ K.eventually_distance_bound_of_rationality hp.out q 1)) q).symm.trans (valuation_condition_iff_cartier_1.1 (matrix_congruent_of_equiv hp.out (β := 1)
    ⟨0, .of k, Matrix.ext fun i j => by
      simpa [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le, Matrix.one_apply] using congrArg (Int.cast : ℤ → ℚ) (hk i j)⟩) q)
  rwa [cartier_iff_substitution_radius, endpoint_order_one, map_sub, map_one] at this
end
theorem equivariant_domain_prime_relation {D : IsHypersurfacePresentation} {p : ℕ} [Fact p.Prime] {u γ t} (q : prime_matrix_type p) (root_system_element : TwoPointTestFunction u γ) (weierstrass_invariants_and_torsion_mem : MatrixReduction.EquivariantDomainMap (D := D) q.1.1 u t) {a b}
    (a1 : ad D.L _ (le_iterate_succ_of_le_cube _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) *ᵥ a = 0) (evr_100 : ad D.L _ (le_iterate_succ_of_le_cube _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) *ᵥ b = 0) (a2 : eval_polynomial_substitution q γ *ᵥ a = a) (blm_100 : eval_polynomial_substitution q γ *ᵥ b = b) :
    ad D.L _ a *ᵥ b = 0 := by
  obtain ⟨m, weierstrass_invariants_and_torsion_mem⟩ := weierstrass_invariants_and_torsion_mem
  have az : ∀ x : complex_coordinate_condition D.n ℤ, fib_100.pairing_condition_of_abs_det_le (ad D.L ℤ x) = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) := fun x => Matrix.ext fun i j => by
    simp [ad, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.sum_apply, -zsmul_eq_mul]
  have tendsto_inv_pow_at_top_zero : 0 < ‖(q.1.1 : ℚ_[q.1.1])‖ := K.padic_norm_nat_cast_pos q q.1.2.pos
  have k : ∀ {a}, ad D.L _ (le_iterate_succ_of_le_cube _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) *ᵥ a = 0 → eval_polynomial_substitution q γ *ᵥ a = a → ∃ N : ℚ_[q.1.1], N ≠ 0 ∧ ∀ j : ℕ, ∃ x, ad D.L ℤ t *ᵥ x = 0 ∧
      (∀ i, (q.1.1 : ℤ) ^ j ∣ (u (q.1.1 ^ j) *ᵥ x - x) i) ∧ ‖N • a - le_iterate_succ_of_le_cube _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x)‖ ≤ ‖(q.1.1 : ℚ_[q.1.1])‖ ^ j := fun {a} a1 a2 => by
    obtain ⟨N, is_compatible_lie_extension, h⟩ := level_presentation_criterion (LinearMap.ker (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)).mulVecLin) (a := a) (mem_rat_span_iff_forall_linear.2 fun φ => by
      rw [LinearMap.mem_ker, mulVecLin_apply, linear_map_comp_mul_vec, ← ad_rat_cast_1, a1]; exact funext fun _ => map_zero φ)
    refine ⟨N, Nat.cast_ne_zero.2 is_compatible_lie_extension.ne', fun j => (h _ (pow_pos tendsto_inv_pow_at_top_zero j)).imp fun x h => ⟨fib_100.integer_matrix_map_injective (by
      rw [fib_100.int_mul_vec_cast_rat, az, fib_100.aeval_complex_zero_iff]; exact h.1), eval_eq_zero_iff_dvd.2 ?_, h.2⟩⟩
    have := ((cartier_iff_substitution_radius.1 (root_system_element.int (q := q))).exi_110 one_pos.le _).trans ((one_mul _).trans_le h.2)
    rw [mulVec_sub, mulVec_smul, a2] at this
    rw [integer_vector_cast_relation, ← dist_eq_norm]
    exact (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le ((dist_eq_norm _ _).trans_le (padic_norm_le_prime_pow root_system_element q j x))
      ((IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le ((dist_eq_norm' _ _).trans_le this) ((dist_eq_norm _ _).trans_le h.2))))
  obtain ⟨N, is_compatible_lie_extension, ha⟩ := k a1 a2
  obtain ⟨N', exists_symplectic_action_with_shift, hb⟩ := k evr_100 blm_100
  refine (smul_eq_zero_iff_right (mul_ne_zero is_compatible_lie_extension exists_symplectic_action_with_shift)).1 (jacobian_power_relation_specialization (r := ‖N' • b‖ + 2) fun j => ?_)
  obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound⟩ := ha (j + m)
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := hb (j + m)
  have le := pow_le_pow_of_le_one tendsto_inv_pow_at_top_zero.le (padic_inv_norm_le_of_dvd q _) (Nat.le_add_right j m)
  have h1 := eval_eq_zero_iff_dvd.1 (weierstrass_invariants_and_torsion_mem x y j x1 mixed_anticommutator_eq_scaled_delta fun i => ⟨deformed_anticommutator i, y2 i⟩)
  rw [fib_100.int_mul_vec_cast_rat, az, ← cast_mul_vec_1, ← ad_rat_cast_1] at h1
  have h2 := ((padic_ad_radius_bound D.L _).exi_110 (norm_nonneg _) (N' • b)).trans (mul_le_mul_of_nonneg_right (cubic_parameter_bound.trans le) (norm_nonneg _))
  have h3 := ((padic_ad_radius_bound D.L (le_iterate_succ_of_le_cube _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x))).exi_110 (norm_nonneg _) _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (by simpa using (eval_eq_zero_iff_dvd (l := q.1.1) (b := x) (j := 0)).1 (by simp))).trans (h_le_4472.trans le))
  refine (le_of_eq_of_le (congrArg norm ?_) norm_add₃_le).trans ((add_le_add_three h2 h3 h1).trans_eq (by ring))
  rw [ad_sub_1, ad_smul_of_comm_ring, sub_mulVec, mulVec_sub, smul_mulVec, mulVec_smul _ N', smul_smul]
  abel
theorem prime_matrix_of_polynomial_family (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (local_condition_of_not_dvd : fib_100.polynomial_analyticity_condition_1) (first_factor_relation_of_product : polynomial_family_property_1) : prime_matrix_condition := by
  intro D C σ y u U m a
  obtain ⟨u', w, -⟩ := (fib_100.local_matrix_mul_vec_mem D (fib_100.graded_matrix_ring C) σ y y u m).1
  have o := lie_compatible_of_small_range a
  obtain ⟨V, l, t, e⟩ := (lie_normalizer_reduction_1 D U y).1 o
  have q : derivation_residue_set V ⊓ D.pp y = derivation_residue_set U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (derivation_residue_set_le_iff.2 l)) (by
    rw [finrank_residue_inf_plane o, finrank_residue_inf_plane t.1]; exact Nat.mul_le_mul_left 2 ((polynomial_continuity_2 D U y o).2.1 V t.1 e.ge).1)
  obtain ⟨H, h⟩ : ∃ H : RootCorootAxioms D.n, ∀ z, z ∈ H ↔ ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field z = 0 :=
    ⟨LinearMap.ker ((ad D.L ℝ y).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  have s : U = V ⊔ U ⊓ H := le_antisymm (fun z k => by
    obtain ⟨b, evr_100, blm_100⟩ := exists_orthogonal_projection_1 V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
      (congrFun (pairing_radical_eq_zero t.1 _ (rational_cast_mem_real_span a) (real_pairing_zero_of_rat_pairing_zero k)) j)) z
    have c := sub_mem k (l evr_100)
    exact Submodule.mem_sup.2 ⟨b, evr_100, z - b, ⟨c, (h _).2 (pairing_radical_eq_zero t.1 _ (q.ge ⟨o.2.2 _ c, _, rfl⟩).1 fun x r => by
      rw [ad_skew_adjoint, real_pairing_zero_of_rat_pairing_zero blm_100 _ (ad_mem_of_mem_derivation_residue t.1.2.2 x r), neg_zero])⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  exact (congrArg₂ (FinitePrefixPermutation u) s s).mpr ((fib_100.k D u u' w _ _ (local_condition_of_not_dvd D _ σ y u V m t)).2.1 (U ⊓ H) (U ⊓ H)
    fun N p a k => ⟨a, k, fun i => first_factor_relation_of_product D _ σ y u m a ((h _).1 k.2) N i p⟩).2


end finite_scale_index.RankedValueSpace
