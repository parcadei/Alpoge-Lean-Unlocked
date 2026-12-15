module
public import P.MemSpanIffExistsLinearCombination_M13040

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33.Order
open MvPolynomial w_arith.V.EffectiveForm_1

variable (E : FinitelyIndexedField) {G : ℕ → ℕ}

def extended_coordinate_array {g m : ℕ} (z : Fin g → E.K) (j : Fin m → E.K) (d : E.K) :
    (Fin g ⊕ (Fin m × Fin m)) × Fin m → E.K :=
  fun q => Sum.elim (fun k => z k * j q.2) (fun p => if p.1 = q.2 then -d * j p.2 else 0) q.1

theorem sum_coordinate_relation {g m : ℕ} (z : Fin g → E.K) (j : Fin m → E.K) (d : E.K)
    (a : Fin g ⊕ (Fin m × Fin m) → E.K) (i : Fin m) :
    ∑ q, a q * extended_coordinate_array E z j d (q, i) =
      (∑ k, a (Sum.inl k) * z k) * j i - d * ∑ n, a (Sum.inr (i, n)) * j n := by
  simp only [extended_coordinate_array, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero,
    Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [Finset.sum_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem mul_mono_mem_span {m : ℕ} {j : Fin m → E.K} {e w : E.K} (he : e ∈ rat_adjoin_range E.y)
    (hw : w ∈ Submodule.span (rat_adjoin_range E.y) (Set.range j)) : e * w ∈ Submodule.span (rat_adjoin_range E.y) (Set.range j) := by
  have h := Submodule.smul_mem _ (⟨e, he⟩ : rat_adjoin_range E.y) hw
  simpa [Subalgebra.smul_def] using h

theorem span_coordinate_bound (hG : Num_100 G) (hS : CommonModulusApproximation_1 G) (hK : integral_field_extension_condition_2 G) {g m s : ℕ} {z : Fin g → E.K}
    {j : Fin m → E.K} {O : Subring E.K} {d : E.K} {J : Set E.K}
    (hO : (O : Set E.K) = Submodule.span (rat_adjoin_range E.y) (Set.range z)) (has_matrix_derivative_at_ratio : d ≠ 0)
    (blo_104 : ∀ x, x ∈ J ↔ x ∈ Submodule.span (rat_adjoin_range E.y) (Set.range j)) (h_loc_5449 : d ∈ J) (h_mem_1090 : ∀ x ∈ J, x ∈ O)
    (hs1 : 1 ≤ s) (hτ : Fintype.card E.τ ≤ s) (hgs : g ≤ s) (hms : m ≤ s) (hzs : ∀ k, Alg_102 s E.y (z k))
    (hjs : ∀ i, Alg_102 s E.y (j i)) (hds : Alg_102 s E.y d) :
    ∃ z' : Fin (G (G^[3] s)) → E.K, (∀ r, Alg_102 (G^[10] s) E.y (z' r)) ∧
      (Submodule.span (rat_adjoin_range E.y) (Set.range z') : Set E.K) = root_relation_subgroup J := by
  classical
  have h_mem_1466 := hS.1.1
  have hR := hS.1.2.1
  have hle : ∀ i k, i ≤ k → G^[i] s ≤ G^[k] s := fun i k hik => hG.iterate_le_size_add_mul hik le_rfl
  have h_loc_24887 : ∀ i, Alg_102 (G s) E.y (E.y i) := (h_mem_1466 E s _ _ hds hds).2.2.2.2.1
  have hy : ∀ n, 1 ≤ n → ∀ i, Alg_102 (G^[n] s) E.y (E.y i) := fun n hn i =>
    alg_111 (h_loc_24887 i) (hle 1 n hn)
  have hfv : E.Inv_100 (G^[3] s) (extended_coordinate_array E z j d) := by
    refine ⟨hτ.trans (hle 0 3 (by norm_num)), ?_, ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      have h1 : m * m ≤ G^[1] s := hG.mat_101 (i := 0) hms hms
      have h2 : g + m * m ≤ G^[2] s := hG.lev_100 (hgs.trans (hle 0 1 (by norm_num))) h1
      exact hG.mat_101 h2 (hms.trans (hle 0 2 (by norm_num)))
    · rintro ⟨k | ⟨i', n⟩, i⟩
      · exact alg_111 (h_mem_1466 E s _ _ (hzs k) (hjs i)).2.1 (hle 1 3 (by norm_num))
      · simp only [extended_coordinate_array, Sum.elim_inr]
        split_ifs
        · have hnd : Alg_102 (G s) E.y (-d) := (h_mem_1466 E s _ _ hds hds).2.2.1
          have h := (h_mem_1466 E (G s) _ _ hnd (alg_111 (hjs n) (hle 0 1 (by norm_num)))).2.1
          exact alg_111 h (hle 2 3 (by norm_num))
        · simpa using alg_111 ((h_mem_1466 E s _ _ hds hds).2.2.2.2.2 0 (by simp)) (hle 1 3 (by norm_num))
  have hκ : Fintype.card (Fin g ⊕ (Fin m × Fin m)) ≤ G^[3] s := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have h1 : m * m ≤ G^[1] s := hG.mat_101 (i := 0) hms hms
    exact (hG.lev_100 (hgs.trans (hle 0 1 (by norm_num))) h1).trans (hle 2 3 (by norm_num))
  have hfy : E.Inv_100 (G^[3] s) E.y :=
    ⟨hτ.trans (hle 0 3 (by norm_num)), hτ.trans (hle 0 3 (by norm_num)), hy 3 (by norm_num)⟩
  obtain ⟨b, hb, hme_100, szp_100⟩ := exists_siegel_family_coefficients hK E E.y _ hfy hfv hκ
  have hrel : ∀ r i, (d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k) * j i =
      ∑ n, aeval E.y (b r (Sum.inr (i, n))) * j n := fun r i => by
    have h := hme_100 r i
    rw [sum_coordinate_relation] at h
    rw [mul_assoc, sub_eq_zero.mp h, ← mul_assoc, inv_mul_cancel₀ has_matrix_derivative_at_ratio, one_mul]
  have hz' : ∀ r, Alg_102 (G^[10] s) E.y (d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k) := fun r => by
    have hβ : ∀ q, Alg_102 (G^[5] s) E.y (aeval E.y (b r q)) := fun q =>
      alg_of_size_normalized_eval hR E (g := G^[4] s) (hy 4 (by norm_num)) (hb r q)
    have hsum := algebraic_size_sum hR E (g := G^[6] s) (fun k =>
      (h_mem_1466 E (G^[5] s) _ _ (hβ (Sum.inl k)) (alg_111 (hzs k) (hle 0 5 (by norm_num)))).2.1)
      (hs1.trans (hle 0 6 (by norm_num)))
    have h_loc_9582 : Alg_102 (G^[8] s) E.y (∑ k, aeval E.y (b r (Sum.inl k)) * z k) := by
      refine alg_111 hsum ?_
      rw [Fintype.card_fin, show G^[8] s = G (G^[7] s) from Function.iterate_succ_apply' G 7 s]
      exact hG.1 (hG.lev_100 le_rfl (hgs.trans (hle 0 6 (by norm_num))))
    have hinv := (h_mem_1466 E (G^[8] s) _ _ (alg_111 hds (hle 0 8 (by norm_num))) h_loc_9582).2.2.2.1
    exact (h_mem_1466 E (G^[9] s) _ _ hinv (alg_111 h_loc_9582 (hle 8 9 (by norm_num)))).2.1
  refine ⟨fun r => d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k, hz', ?_⟩
  ext v
  simp only [SetLike.mem_coe, root_relation_subgroup, Set.mem_ofPred_eq]
  rw [mem_span_iff_exists_linear_combination]
  constructor
  · rintro ⟨e, he, rfl⟩ x hx
    obtain ⟨c, hc, rfl⟩ := (mem_span_iff_exists_linear_combination E j).mp ((blo_104 x).mp hx)
    rw [blo_104, Finset.sum_mul]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [mul_assoc]
    refine mul_mono_mem_span E (he r) ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    refine mul_mono_mem_span E (hc i) ?_
    rw [hrel]
    exact (mem_span_iff_exists_linear_combination E j).mpr ⟨_, fun n => aeval_mem_rat_adjoin_range _, rfl⟩
  · intro wed_100
    obtain ⟨a, ha, hva⟩ := (mem_iff_exists_rat_adjoin_sum hO).mp (h_mem_1090 _ (wed_100 d h_loc_5449))
    have h_mem_362 : ∀ i, j i ∈ J := fun i => (blo_104 _).mpr (Submodule.subset_span ⟨i, rfl⟩)
    choose e he h_loc_20351 using fun i => (mem_span_iff_exists_linear_combination E j).mp ((blo_104 _).mp (wed_100 (j i) (h_mem_362 i)))
    obtain ⟨f, hf, finite_place_sum_of_projective_image⟩ := szp_100 (Sum.elim a fun p => e p.1 p.2) (by rintro (k | p) <;> simp [ha, he])
      (fun i => by
        rw [sum_coordinate_relation]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← hva, ← h_loc_20351 i]
        ring)
    refine ⟨f, hf, ?_⟩
    have hv' : v = d⁻¹ * ∑ k, a k * z k := by rw [← hva]; field_simp
    rw [hv']
    have ha' : ∀ k, a k = ∑ r, f r * aeval E.y (b r (Sum.inl k)) := fun k => by
      have h := finite_place_sum_of_projective_image (Sum.inl k)
      simpa using h
    have hsum : ∑ k, a k * z k = ∑ r, f r * ∑ k, aeval E.y (b r (Sum.inl k)) * z k := by
      simp_rw [ha']
      exact sum_mul_reassoc E f _ z
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

end w_arith.number_field_absolute_value_condition_33.Order
