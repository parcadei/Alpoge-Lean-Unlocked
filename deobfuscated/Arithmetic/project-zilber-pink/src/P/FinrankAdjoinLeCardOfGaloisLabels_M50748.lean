import P.ExistsAdjoinCoeffsOfValuationCover_M03054

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Top.AbsoluteValueExtension
open Polynomial Finset IntermediateField Module

variable {m r : ℕ} {c : Fin (m + 1) → ℕ} {ν : AbsoluteValue ℂ ℝ} {x a : ℂ}
def G (c : Fin (m + 1) → ℕ) : ℚ[X] := ∑ i, C (c i : ℚ) * ∏ j ∈ univ.erase i, (X - C ((j : ℕ) : ℚ))
theorem aeval_interpolation_sum (x : ℂ) : aeval x (G c) = ∑ i, (c i : ℂ) * ∏ j ∈ univ.erase i, (x - (j : ℕ)) := by
  simp only [G, map_sum, map_mul, map_prod, map_sub, aeval_X, map_natCast]
theorem nat_degree_specialization_le_3 : (G c).natDegree ≤ m := natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans
  ((natDegree_prod_le _ _).trans (by simp only [natDegree_X_sub_C]; simp))
theorem curve_eq_complexified_matrix (h : x ∈ (G c).rootSet ℂ) : star x = x := Complex.conj_eq_iff_im.2 (by_contra fun ne => by
  obtain ⟨symmetric_shear_conjugation, e⟩ := mem_rootSet.1 h
  have z : ∀ j : ℕ, x - j ≠ 0 := fun j k => ne (by rw [sub_eq_zero.1 k, Complex.natCast_im])
  have s : (∑ i, (c i : ℂ) * (x - (i : ℕ))⁻¹) * ∏ j : Fin (m + 1), (x - (j : ℕ)) = 0 := by
    rw [← e, aeval_interpolation_sum, sum_mul]
    exact sum_congr rfl fun i _ => by rw [← mul_prod_erase _ _ (mem_univ i), mul_assoc, inv_mul_cancel_left₀ (z i)]
  have t := congrArg Complex.im ((mul_eq_zero.1 s).resolve_right (prod_ne_zero_iff.2 fun j _ => z j))
  have u : (∑ i, (c i : ℝ) / Complex.normSq (x - (i : ℕ))) * -x.im = 0 := by
    rw [sum_mul]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) ((Complex.im_sum _ _).symm.trans t)
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.inv_im, Complex.sub_im]
    ring
  have v := (sum_eq_zero_iff_of_nonneg fun i _ => div_nonneg (c i).cast_nonneg (Complex.normSq_nonneg _)).1
    ((mul_eq_zero.1 u).resolve_right (neg_ne_zero.2 ne))
  refine symmetric_shear_conjugation (sum_eq_zero fun i k => ?_)
  rw [Nat.cast_eq_zero.1 ((div_eq_zero_iff.1 (v i k)).resolve_right (Complex.normSq_pos.2 (z i)).ne'), Nat.cast_zero, C_0,
    zero_mul])
def evaluation_pair_mem_relation (m R : ℕ) : Set ℂ := ⋃ c : Fin (m + 1) → Fin R, (G fun i => c i).rootSet ℂ

theorem finrank_adjoin_le_card_of_galois_labels {f : ℤ[X]} (local_congruence_of_intertwining : f.Monic) (h : aeval a f = 0) : FiniteDimensional ℚ ℚ⟮a⟯ ∧ finrank ℚ ℚ⟮a⟯ ≤ f.natDegree := by
  have e : aeval a (f.map (algebraMap ℤ ℚ)) = 0 := (aeval_map_algebraMap ℚ a f).trans h
  have i : IsIntegral ℚ a := ⟨_, local_congruence_of_intertwining.map _, e⟩
  exact ⟨adjoin.finiteDimensional i, (adjoin.finrank i).trans_le
    ((natDegree_le_natDegree (minpoly.min ℚ a (local_congruence_of_intertwining.map _) e)).trans natDegree_map_le)⟩

section
variable (nonarchimedean_sum_le_one_mul : IsNonarchimedean ν) (p : r.Prime) (h : ν r < 1) (bifiltration_and_deriv_compatibility_of_over : m < r)
include nonarchimedean_sum_le_one_mul p h bifiltration_and_deriv_compatibility_of_over
theorem specialization_of_eventually_local {K : BoundedLieFiltration} [FiniteDimensional ℚ K] (d : finrank ℚ K ≤ m) (hx : x ∈ K) (x1 : ν x ≤ 1) :
    ∃ b ∈ evaluation_pair_mem_relation m (r ^ (m + 1)), ν (x - b) < ν r := by
  have ρ : 0 < ν r := ν.pos (Nat.cast_ne_zero.2 p.ne_zero)
  obtain ⟨g, e, i₁, g1⟩ := Fintype.not_linearIndependent_iff.1 (show ¬ LinearIndependent ℤ fun i : Fin (m + 1) =>
      ∏ j ∈ univ.erase i, ((⟨x, hx⟩ : K) - (j : ℕ)) from fun l => by
    have := ((LinearIndependent.iff_fractionRing ℤ ℚ).1 l).fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega)
  replace e := congrArg (algebraMap K ℂ) e
  simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast, map_prod, map_sub, map_natCast, map_zero] at e
  change ∑ i, (g i : ℂ) * ∏ j ∈ univ.erase i, (x - (j : ℕ)) = 0 at e
  obtain ⟨g', hg, gc⟩ := extract_gcd g univ_nonempty
  have γ : ((univ.gcd g : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 fun z => g1 (by rw [hg _ (mem_univ _), z, zero_mul])
  have e' : ∑ i, (g' i : ℂ) * ∏ j ∈ univ.erase i, (x - (j : ℕ)) = 0 := mul_left_cancel₀ γ (by
    rw [mul_zero, mul_sum, ← e]
    exact sum_congr rfl fun i k => by rw [← mul_assoc, ← Int.cast_mul, ← hg i k])
  obtain ⟨i, hi⟩ : ∃ i, ¬ (r : ℤ) ∣ g' i := not_forall.1 fun k =>
    (Nat.prime_iff_prime_int.1 p).not_dvd_one (gc ▸ dvd_gcd fun i _ => k i)
  have R : (0 : ℤ) < (r ^ (m + 1) : ℕ) := Int.natCast_pos.2 (pow_pos p.pos _)
  have k : ∀ j, ∃ (s : Fin (r ^ (m + 1))) (q : ℤ), ((s : ℕ) : ℤ) = g' j - r ^ (m + 1) * q := fun j =>
    ⟨⟨(g' j % (r ^ (m + 1) : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ R.ne')).2 (Int.emod_lt_of_pos _ R)⟩, _,
      (Int.toNat_of_nonneg (Int.emod_nonneg _ R.ne')).trans ((Int.emod_def _ _).trans (by rw [Nat.cast_pow]))⟩
  choose s q hs using k
  have v1 : ν (aeval x (G fun j => s j)) ≤ ν r ^ (m + 1) := by
    rw [aeval_interpolation_sum, ← ν.map_neg, ← zero_sub, ← e', ← sum_sub_distrib]
    refine sum_induction _ (fun y => ν y ≤ _) (fun _ _ a b => (nonarchimedean_sum_le_one_mul _ _).trans (max_le a b)) (ν.map_zero.trans_le (by positivity))
      fun j _ => ?_
    rw [← sub_mul, ← Int.cast_natCast (s j : ℕ), hs, ← Int.cast_sub, sub_sub_cancel, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      mul_assoc, map_mul, map_pow, map_mul, map_prod]
    exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (integer_specialization_nonvanishing nonarchimedean_sum_le_one_mul _) (by positivity)
      (prod_le_one₀ (fun _ _ => ν.nonneg _) fun l _ => le_valuation_sub_of_perturbations nonarchimedean_sum_le_one_mul x1 (weight_le_one_1 nonarchimedean_sum_le_one_mul l)))
  have v2 : ν (aeval ((i : ℕ) : ℂ) (G fun j => s j)) = 1 := by
    rw [aeval_interpolation_sum, sum_eq_single i (fun j _ ne => by rw [prod_eq_zero (mem_erase.2 ⟨ne.symm, mem_univ _⟩) (sub_self _), mul_zero])
      (fun z => (z (mem_univ _)).elim), map_mul, map_prod, ← Int.cast_natCast (s i : ℕ), exists_adjoin_coeffs_of_valuation_cover nonarchimedean_sum_le_one_mul p h fun z => hi (by
        rw [hs] at z
        exact (dvd_sub_left ((dvd_pow_self _ m.succ_ne_zero).mul_right _)).1 z), one_mul]
    refine prod_eq_one fun j hj => ?_
    rw [show ((i : ℕ) : ℂ) - (j : ℕ) = (((i : ℕ) - (j : ℕ) : ℤ) : ℂ) by push_cast; rfl]
    exact exists_adjoin_coeffs_of_valuation_cover nonarchimedean_sum_le_one_mul p h fun z => (mem_erase.1 hj).1 (Fin.ext (by
      have := Int.eq_zero_of_abs_lt_dvd z (abs_lt.2 (by omega)); omega))
  by_contra! nonproportional_of_distinct_unit_residues
  have pr : ∀ M : Multiset ℂ, (∀ b ∈ M, ν r ≤ ν (x - b)) →
      ν r ^ M.card * ν (M.map (((i : ℕ) : ℂ) - ·)).prod ≤ ν (M.map (x - ·)).prod := fun M => by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons b M ih =>
      intro k
      have shifted_commutator_sandwich_eq_zero := k b (Multiset.mem_cons_self _ _)
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, map_mul, pow_succ']
      rw [mul_mul_mul_comm, ← sub_add_sub_cancel _ x b]
      refine mul_le_mul ((mul_le_mul_of_nonneg_left (nonarchimedean_sum_le_one_mul _ _) ρ.le).trans ?_) (ih fun y hy => k y (Multiset.mem_cons_of_mem hy))
        (by positivity) (ν.nonneg _)
      rw [mul_max_of_nonneg _ _ ρ.le]
      exact max_le ((mul_le_of_le_one_right ρ.le (le_valuation_sub_of_perturbations nonarchimedean_sum_le_one_mul (weight_le_one_1 nonarchimedean_sum_le_one_mul i) x1)).trans shifted_commutator_sandwich_eq_zero) (mul_le_of_le_one_left (ν.nonneg _) h.le)
  have sp := (IsAlgClosed.splits ((G fun j => s j).map (algebraMap ℚ ℂ))).eval_eq_prod_roots
  have := mul_le_mul_of_nonneg_left (pr ((G fun j => s j).map (algebraMap ℚ ℂ)).roots fun b hb =>
    nonproportional_of_distinct_unit_residues b (Set.mem_iUnion.2 ⟨s, mem_rootSet'.2 (mem_aroots'.1 hb)⟩)) (ν.nonneg ((G fun j => s j).map (algebraMap ℚ ℂ)).leadingCoeff)
  rw [mul_left_comm, ← map_mul, ← map_mul, ← sp, ← sp, eval_map_algebraMap, eval_map_algebraMap, v2, mul_one] at this
  exact (this.trans v1).not_gt (pow_lt_pow_right_of_lt_one₀ ρ h
    (Nat.lt_succ_of_le ((card_roots' _).trans (natDegree_map_le.trans nat_degree_specialization_le_3))))
theorem mab_100 {K : BoundedLieFiltration} [FiniteDimensional ℚ K] (d : finrank ℚ K ≤ m) (hx : x ∈ K) (x0 : x ≠ 0) :
    ∃ b ∈ adjoin ℚ (evaluation_pair_mem_relation m (r ^ (m + 1))), ν (x - b) < ν x := by
  have tendsto_inv_pow_at_top_zero : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.ne_zero
  have ρ := ν.pos tendsto_inv_pow_at_top_zero
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_mem_Ioc_zpow (ν.pos x0) ((one_lt_inv₀ ρ).2 h)
  have z := zpow_pos ρ (k + 1)
  rw [inv_zpow] at shifted_commutator_sandwich_eq_zero mul_106
  obtain ⟨b, hb, l⟩ := specialization_of_eventually_local nonarchimedean_sum_le_one_mul p h bifiltration_and_deriv_compatibility_of_over d (mul_mem hx (zpow_mem (K.natCast_mem r) (k + 1))) (by
    rw [map_mul, map_zpow₀]; exact (mul_le_mul_of_nonneg_right mul_106 z.le).trans_eq (inv_mul_cancel₀ z.ne'))
  refine ⟨b / r ^ (k + 1), div_mem (subset_adjoin _ _ hb) (zpow_mem (IntermediateField.natCast_mem _ r) _), lt_of_mul_lt_mul_right ?_ z.le⟩
  refine lt_trans ?_ (mul_lt_mul_of_pos_right shifted_commutator_sandwich_eq_zero z)
  rwa [← map_zpow₀ ν _ (k + 1), ← map_mul, sub_mul, div_mul_cancel₀ _ (zpow_ne_zero _ tendsto_inv_pow_at_top_zero), map_zpow₀, zpow_add_one₀ ρ.ne',
    inv_mul_cancel_left₀ (zpow_ne_zero _ ρ.ne')]
theorem exists_rat_approx_aeval_of_unit_deriv {f : ℤ[X]} (local_congruence_of_intertwining : f.Monic) (d : f.natDegree * f.natDegree ≤ m) (ha : aeval a f = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ b ∈ adjoin ℚ (evaluation_pair_mem_relation m (r ^ (m + 1))), ν (a - b) < ε := by
  have galois_valuation_estimate := @mab_100 m r ν
  generalize adjoin ℚ (evaluation_pair_mem_relation m (r ^ (m + 1))) = F at galois_valuation_estimate ⊢
  let N := adjoin F ((f.map (algebraMap ℤ F)).rootSet ℂ)
  have : (f.map (algebraMap ℤ F)).IsSplittingField F N := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have := IsSplittingField.finiteDimensional N (f.map (algebraMap ℤ F))
  have := Normal.of_isSplittingField (E := N) (f.map (algebraMap ℤ F))
  have : IsGalois F N := {}
  let ι := algebraMap N ℂ
  obtain ⟨a, rfl⟩ : ∃ a' : N, ι a' = a :=
    ⟨⟨a, subset_adjoin _ _ (mem_rootSet.2 ⟨(local_congruence_of_intertwining.map _).ne_zero, (aeval_map_algebraMap F a f).trans ha⟩)⟩, rfl⟩
  have h' : exists_computable_bound ν ι r < 1 := (congrArg ν (map_natCast ι r)).trans_lt h
  have ha' : aeval a f = 0 := (map_eq_zero ι).1 ((aeval_algHom_apply ι.toIntAlgHom a f).symm.trans ha)
  obtain ⟨b, hb⟩ := exists_approx_of_decomposition_invariant (F := F) (a := a) (is_nonarchimedean_induced_bound nonarchimedean_sum_le_one_mul ι) p.ne_zero h' (fun σ iso => sub_eq_zero.1 (by_contra fun ne => by
    obtain ⟨_, d1⟩ := finrank_adjoin_le_card_of_galois_labels local_congruence_of_intertwining ha
    obtain ⟨_, d2⟩ := finrank_adjoin_le_card_of_galois_labels (a := ι (σ a)) local_congruence_of_intertwining
      ((aeval_algHom_apply (ι.comp (σ : N →+* N)).toIntAlgHom a f).trans (by rw [ha', map_zero]))
    obtain ⟨b, hb, l⟩ := galois_valuation_estimate nonarchimedean_sum_le_one_mul p h bifiltration_and_deriv_compatibility_of_over (K := ℚ⟮ι (σ a)⟯ ⊔ ℚ⟮ι a⟯) ((finrank_sup_le _ _).trans ((Nat.mul_le_mul d2 d1).trans d))
      (sub_mem (le_sup_left (a := ℚ⟮ι (σ a)⟯) (mem_adjoin_simple_self _ _))
        (le_sup_right (b := ℚ⟮ι a⟯) (mem_adjoin_simple_self _ _))) (map_sub ι _ _ ▸ (map_ne_zero ι).2 ne)
    exact l.not_ge (inertia_action_of_finite_order (is_nonarchimedean_induced_bound nonarchimedean_sum_le_one_mul ι) p h' (σ : N →+* N) iso local_congruence_of_intertwining ((Nat.le_mul_self _).trans_lt (d.trans_lt bifiltration_and_deriv_compatibility_of_over)) ha'
      (σ.commutes ⟨b, hb⟩)))) e
  exact ⟨b, b.2, hb⟩
end

def RationalBoxApproximation (S : Set ℂ) : Prop := ∀ σ : ℂ ≃+* ℂ, ∀ a ∈ S, σ a ∈ S ∧ σ (star a) = star (σ a)
theorem RationalBoxApproximation.exists_spanning_families_of_power_bound {S : Set ℂ} (h : RationalBoxApproximation S) : RationalBoxApproximation (adjoin ℚ S) := fun σ a ha => by
  induction ha using adjoin_induction with
  | mem x hx => exact ⟨subset_adjoin _ _ (h σ x hx).1, (h σ x hx).2⟩
  | algebraMap q => simp
  | add x y _ _ u v => exact ⟨map_add σ x y ▸ add_mem u.1 v.1, by rw [star_add, map_add, map_add, star_add, u.2, v.2]⟩
  | inv x _ u => exact ⟨map_inv₀ σ x ▸ inv_mem u.1, by rw [star_inv₀, map_inv₀, map_inv₀, star_inv₀, u.2]⟩
  | mul x y _ _ u v => exact ⟨map_mul σ x y ▸ mul_mem u.1 v.1, by rw [star_mul', map_mul, map_mul, star_mul', u.2, v.2]⟩
theorem logarithmic_size_estimate {S : Set ℂ} (h : ∀ a ∈ S, star a = a) : ∀ a ∈ adjoin ℚ S, star a = a := fun a ha => by
  induction ha using adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap q => simp
  | add x y _ _ u v => rw [star_add, u, v]
  | inv x _ u => rw [star_inv₀, u]
  | mul x y _ _ u v => rw [star_mul', u, v]
theorem laurent_equiv_compatibility {g : ℚ[X]} (σ : ℂ ≃+* ℂ) (h : a ∈ g.rootSet ℂ) : σ a ∈ g.rootSet ℂ :=
  mem_rootSet.2 ⟨(mem_rootSet.1 h).1, (aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom a g).trans (by
    rw [(mem_rootSet.1 h).2, map_zero])⟩

theorem exi_138 : eventual_linear_change_height_criterion := fun s n cm => by
  obtain ⟨r, mul_mem_both, p⟩ := Nat.exists_infinite_primes (n * n + n * s.sup (fun E => finrank ℚ E) + 4)
  have mul_pow_add_sq_le : 0 < 4 * r := by omega
  let g : ℚ[X] := X ^ (4 * r) - C 1
  have scaled_observable_preserves_invariant_tensors : ∀ z : ℂ, z ∈ g.rootSet ℂ ↔ z ^ (4 * r) = 1 := fun z => by
    rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero mul_pow_add_sq_le 1)]; simp [sub_eq_zero]
  have re : ∀ a ∈ evaluation_pair_mem_relation (n * n) (r ^ (n * n + 1)), star a = a := fun a h => curve_eq_complexified_matrix (Set.mem_iUnion.1 h).choose_spec
  let S := (evaluation_pair_mem_relation (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) ∪ ⋃ E : s, (E.1 : Set ℂ)
  have fd : FiniteDimensional ℚ (adjoin ℚ S) := by
    have : Finite ↥(evaluation_pair_mem_relation (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) :=
      (Set.finite_iUnion fun _ => rootSet_finite _ _).union (rootSet_finite _ _)
    have := finiteDimensional_adjoin (K := ℚ) (S := evaluation_pair_mem_relation (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) fun a h =>
      IsAlgebraic.isIntegral (h.elim (fun h => ⟨_, mem_rootSet.1 (Set.mem_iUnion.1 h).choose_spec⟩) fun h => ⟨_, mem_rootSet.1 h⟩)
    have := fun E : s => (cm E.1 E.2).1
    rw [adjoin_union, adjoin_iUnion, iSup_congr fun E : s => adjoin_self ℚ E.1]
    infer_instance
  have u : ∀ z : ℂ, z ^ (4 * r) = 1 → z ∈ adjoin ℚ S := fun z h => subset_adjoin _ _ (.inl (.inr ((scaled_observable_preserves_invariant_tensors z).2 h)))
  refine ⟨r, adjoin ℚ S, p, by omega, ⟨fd, ⟨Complex.I, u _ (by rw [pow_mul, Complex.I_pow_four, one_pow]), by simp⟩,
    RationalBoxApproximation.exists_spanning_families_of_power_bound ?_⟩, fun ν nonarchimedean_sum_le_one_mul h f local_congruence_of_intertwining d a ha ε e => ?_, fun E hE => ⟨fun a h => subset_adjoin _ _ (.inr (Set.mem_iUnion.2 ⟨⟨E, hE⟩, h⟩)), ?_⟩⟩
  · rintro σ a ((h | h) | h)
    · have k : σ a ∈ evaluation_pair_mem_relation _ _ := Set.mem_iUnion.2 ⟨_, laurent_equiv_compatibility σ (Set.mem_iUnion.1 h).choose_spec⟩
      exact ⟨.inl (.inl k), by rw [re _ h, re _ k]⟩
    · have k : ∀ z ∈ g.rootSet ℂ, star z = z⁻¹ := fun z h =>
        (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one ((scaled_observable_preserves_invariant_tensors z).1 h) mul_pow_add_sq_le.ne')).symm
      exact ⟨.inl (.inr (laurent_equiv_compatibility σ h)), by rw [k _ h, k _ (laurent_equiv_compatibility σ h), map_inv₀]⟩
    · obtain ⟨E, h⟩ := Set.mem_iUnion.1 h
      exact ((cm E.1 E.2).2.2 σ a h).imp_left fun k => .inr (Set.mem_iUnion.2 ⟨E, k⟩)
  · obtain ⟨b, hb, l⟩ := exists_rat_approx_aeval_of_unit_deriv (m := n * n) nonarchimedean_sum_le_one_mul p h (by omega) local_congruence_of_intertwining (Nat.mul_le_mul d d) ha e
    exact ⟨b, adjoin.mono ℚ _ _ (fun _ k => .inl (.inl k)) hb, logarithmic_size_estimate re b hb, l⟩
  · have z := Complex.isPrimitiveRoot_exp r p.ne_zero
    have l := finrank_le_of_le_right (adjoin_simple_le_iff.2 (u _ (by rw [pow_mul', z.pow_eq_one, one_pow])))
    rw [adjoin.finrank (z.isIntegral p.pos).tower_top, ← cyclotomic_eq_minpoly_rat z p.pos, natDegree_cyclotomic,
      Nat.totient_prime p] at l
    have := Nat.mul_le_mul_left n (le_sup (f := fun E : BoundedLieFiltration => finrank ℚ E) hE)
    omega

end finite_scale_index.Top.AbsoluteValueExtension
