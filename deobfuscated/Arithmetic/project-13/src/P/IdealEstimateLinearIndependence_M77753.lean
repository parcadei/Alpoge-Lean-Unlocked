import P.OrthogonalProjectionApply_M51471
import P.DetEqOneOfNormalized_M64966
import P.DetEqOneOfNormalized_M17899
import P.TraceEqSumInfinitePlaces_M00913

namespace w_arith.AllDegreesForm_1
open NumberField NumberField.mixedEmbedding Module InnerProductSpace
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private theorem house_le_scaled_embedding_norm (x : F) : house x ≤ ‖scaled_mixed_embedding F 1 x‖ := by
  have h := norm_scaled_mixed_embedding_sq F 1 x
  unfold house
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (scaled_mixed_embedding F 1 x))).2 fun σ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [h]
  simpa using Finset.single_le_sum (f := fun w : InfinitePlace F => (w x) ^ 2)
      (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (InfinitePlace.mk σ))

private theorem mixed_embedding_norm_le_degree_mul_house (x : F) : ‖scaled_mixed_embedding F 1 x‖ ≤ finrank ℚ F * house x := by
  have h := norm_scaled_mixed_embedding_sq F 1 x
  have hc : (Fintype.card (InfinitePlace F) : ℝ) ≤ finrank ℚ F := by
    rw [← Embeddings.card F ℂ]
    exact_mod_cast Fintype.card_le_of_surjective _ fun w : InfinitePlace F =>
        ⟨w.embedding, w.mk_embedding⟩
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hs : ∑ w : InfinitePlace F, (w x / (1 : InfinitePlace F → ℝ) w) ^ 2 ≤
      (finrank ℚ F * house x) ^ 2 := by
    calc ∑ w : InfinitePlace F, (w x / (1 : InfinitePlace F → ℝ) w) ^ 2
        ≤ ∑ _w : InfinitePlace F, house x ^ 2 := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [Pi.one_apply, div_one, ← w.norm_embedding_eq]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_embedding_le_house x _) 2
      _ = Fintype.card (InfinitePlace F) * house x ^ 2 := by simp
      _ ≤ (finrank ℚ F * house x) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (hc.trans (le_self_pow₀ hd two_ne_zero)) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity [house_nonneg x]) two_ne_zero).1
      (h ▸ hs)

private theorem local_log_height_sum_bound (d : ℕ) (hd : 0 < d) :
    (d : ℝ) * d * (d : ℝ) ^ Nat.clog 2 d * Real.exp (Real.log d * (1 + Real.log d / 2)) ≤
      Real.exp (4 * (1 + Real.log d) ^ 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hc : (Nat.clog 2 d : ℝ) ≤ 1 + 2 * Real.log d := by
    rcases Nat.lt_or_ge 1 d with h1 | h1
    · have h : ((2 : ℝ) ^ (Nat.clog 2 d).pred) < d := by
        exact_mod_cast Nat.pow_pred_clog_lt_self (by norm_num) h1
      have h' := Real.log_lt_log (by positivity) h
      rw [Real.log_pow] at h'
      have h2 := Real.log_two_gt_d9
      have h3 : (Nat.clog 2 d : ℝ) ≤ ((Nat.clog 2 d).pred : ℝ) + 1 := by
        exact_mod_cast (by rw [Nat.pred_eq_sub_one]; omega : Nat.clog 2 d ≤ (Nat.clog 2 d).pred + 1)
      have h4 : (0 : ℝ) ≤ ((Nat.clog 2 d).pred : ℝ) := Nat.cast_nonneg _
      nlinarith
    · obtain rfl : d = 1 := by omega
      simp
  have ten_101 : (d : ℝ) ^ Nat.clog 2 d = Real.exp (Nat.clog 2 d * Real.log d) := by
    rw [Real.exp_nat_mul, Real.exp_log hd']
  rw [ten_101]
  nth_rewrite 1 [← Real.exp_log hd']
  nth_rewrite 2 [← Real.exp_log hd']
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hc hl]

theorem number_field_prime_condition_holds_6 : number_field_prime_condition_35 := by
  intro F _ _
  set d := finrank ℚ F with h_arg_11332
  have hd : 0 < d := Module.finrank_pos
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let ψ : 𝓞 F →+ euclidean.mixedSpace F :=
      (scaled_mixed_embedding F 1).comp (algebraMap (𝓞 F) F).toAddMonoidHom
  have bounded_field_representation_one : ∀ a : 𝓞 F, a ≠ 0 → 1 ≤ ‖ψ a‖ := fun a ha =>
    (one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe a) (by simpa using ha)).trans
        (house_le_scaled_embedding_norm _)
  have hinj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun a h => by
    by_contra ha
    have h1 := bounded_field_representation_one a ha
    rw [h, norm_zero] at h1
    linarith
  let e : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin d :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis (integralBasis F)).symm
  let v := (RingOfIntegers.basis F).reindex e
  have h_le_85 : (fun i => algebraMap (𝓞 F) F (v i)) = (integralBasis F).reindex e := by
    funext i
    simp [v, integralBasis_apply]
  have wed_100 : LinearIndependent ℝ (ψ ∘ v) :=
    linear_independent_scaled_mixed_embedding F 1 (fun _ => one_ne_zero) _
        (h_le_85 ▸ ((integralBasis F).reindex e).linearIndependent)
  obtain ⟨b, hb, hlo_136, h_loc_22265⟩ := linear_independence_norm_bound_2 _ d (ψ ∘ v) wed_100
  have hrange : Submodule.span ℤ (Set.range b) ≤ LinearMap.range ψ.toIntLinearMap := by
    rw [hlo_136, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, rfl⟩
  have height_linear_forms_le : ∀ k, ‖gramSchmidt ℝ b k‖ ≤ d * Real.exp (log_discriminant F) := by
    refine submodule_independence_bound _ d b _ hb h_loc_22265 fun y _ hy h_loc_16134 => ?_
    have hsub : Submodule.span ℤ (scaled_mixed_embedding F 1 '' ((1 : FractionalIdeal (𝓞 F)⁰ F) : Set F)) ≤
        Submodule.span ℤ (Set.range b) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).1 hx
      rw [hlo_136]
      change ψ a ∈ _
      rw [← v.sum_repr a, map_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [map_zsmul]
        exact zsmul_mem (Submodule.subset_span (Set.mem_range_self (f := ⇑ψ ∘ ⇑v) i)) _
    have h := scaled_lattice_vector_bound F 1 one_ne_zero 1 (fun _ => one_pos) y hy fun x hx =>
        h_loc_16134 x (hsub hx)
    have hD : 0 < |(discr F : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero F)
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, FractionalIdeal.absNorm_one,
        Rat.cast_one, one_mul] at h
    rw [Real.rpow_def_of_pos (by positivity), Real.log_div one_ne_zero hD.ne', Real.log_one,
        zero_sub,
      neg_mul, ← div_eq_mul_inv, ← log_discriminant] at h
    have hs : 1 ≤ √(finrank ℚ F : ℝ) := Real.one_le_sqrt.2 exists_normalized_moment_derivative
    have he := Real.exp_pos (-log_discriminant F)
    calc (1 : ℝ) = Real.exp (log_discriminant F) * Real.exp (-log_discriminant F) := by
          rw [← Real.exp_add]; simp
      _ ≤ Real.exp (log_discriminant F) * ‖y‖ := by gcongr; nlinarith
  have hΛ : 1 ≤ Real.exp (Real.log d * (1 + Real.log d / 2)) :=
    Real.one_le_exp (mul_nonneg (Real.log_nonneg exists_normalized_moment_derivative) (by linarith [Real.log_nonneg exists_normalized_moment_derivative]))
  have hei_109 : ∀ k, 1 / Real.exp (Real.log d * (1 + Real.log d / 2)) ≤ ‖gramSchmidt ℝ b k‖ := by
    intro k
    have h0 := gramSchmidt_def'' ℝ b ⟨0, hd⟩
    rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi))
        (Nat.not_lt_zero _), add_zero]
      at h0
    obtain ⟨a, ha⟩ := hrange (Submodule.subset_span ⟨⟨0, hd⟩, rfl⟩)
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hb.ne_zero ⟨0, hd⟩ (by rw [← ha, map_zero])
    have h1 : 1 ≤ ‖gramSchmidt ℝ b ⟨0, hd⟩‖ := by
      rw [← h0, ← ha]
      exact bounded_field_representation_one a ha0
    have h2 := linear_independence_norm_bound _ d b hb h_loc_22265 ⟨0, hd⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_comm (‖gramSchmidt ℝ b k‖) (Real.exp (Real.log d * (1 + Real.log d / 2)))]
  obtain ⟨U, hU, height_bihomogeneous_le, h_loc_18213⟩ := exists_normalizing_integer_matrix b (by positivity) height_linear_forms_le hei_109
  obtain ⟨ω, hω⟩ := lattice_bound_of_linear_independent ψ hinj v b hb hlo_136 U hU
  have hS := local_log_height_sum_bound d hd
  have hK : (0 : ℝ) ≤ (d : ℝ) ^ Nat.clog 2 d := by positivity
  refine ⟨ω, fun j => ?_, fun a i => ?_⟩
  · have h := (house_le_scaled_embedding_norm _).trans ((le_of_eq (congrArg norm (hω j))).trans (height_bihomogeneous_le j))
    calc house (algebraMap (𝓞 F) F (ω j)) ≤
          d * (d : ℝ) ^ Nat.clog 2 d * (d * Real.exp (log_discriminant F)) := h
      _ = (d * d * (d : ℝ) ^ Nat.clog 2 d) * 1 * Real.exp (log_discriminant F) := by ring
      _ ≤ (d * d * (d : ℝ) ^ Nat.clog 2 d) * Real.exp (Real.log d * (1 + Real.log d / 2)) *
            Real.exp (log_discriminant F) := by gcongr
      _ ≤ independence_constant F * Real.exp (log_discriminant F) := by gcongr; exact hS
  · have hsum : ∑ k, (ω.repr a k : ℝ) • ∑ j, (U k j : ℝ) • b j = ψ a := by
      conv_rhs => rw [← ω.sum_repr a]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zsmul, hω k, Int.cast_smul_eq_zsmul]
    have h := h_loc_18213 (fun k => (ω.repr a k : ℝ)) i
    rw [hsum] at h
    have hn := mixed_embedding_norm_le_degree_mul_house (algebraMap (𝓞 F) F a)
    rw [← h_arg_11332] at hn
    change ‖ψ a‖ ≤ _ at hn
    have hh := house_nonneg (algebraMap (𝓞 F) F a)
    calc |(ω.repr a i : ℝ)| ≤ d * (d : ℝ) ^ Nat.clog 2 d * ‖ψ a‖ /
          (1 / Real.exp (Real.log d * (1 + Real.log d / 2))) := h
      _ ≤ d * (d : ℝ) ^ Nat.clog 2 d * (d * house (algebraMap (𝓞 F) F a)) /
            (1 / Real.exp (Real.log d * (1 + Real.log d / 2))) := by gcongr
      _ = (d * d * (d : ℝ) ^ Nat.clog 2 d * Real.exp (Real.log d * (1 + Real.log d / 2))) *
            house (algebraMap (𝓞 F) F a) := by field_simp
      _ ≤ independence_constant F * house (algebraMap (𝓞 F) F a) := by gcongr; exact hS

end w_arith.AllDegreesForm_1

namespace w_arith.AllDegreesForm_1
open scoped InnerProductSpace
open InnerProductSpace Submodule

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_gram_schmidt_eq_zero_of_mem_span_iio {d : ℕ} (b : Fin d → E) (i : Fin d) {z : E}
    (hz : z ∈ span ℝ (b '' Set.Iio i)) : ⟪gramSchmidt ℝ b i, z⟫_ℝ = 0 := by
  rw [← span_gramSchmidt_Iio] at hz
  have hle : span ℝ (gramSchmidt ℝ b '' Set.Iio i) ≤ (ℝ ∙ gramSchmidt ℝ b i)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2
      (gramSchmidt_orthogonal ℝ b (ne_of_gt hj))
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hz)

private lemma sub_gram_schmidt_mem_span {d : ℕ} (b : Fin d → E) (i : Fin d) :
    b i - gramSchmidt ℝ b i ∈ span ℝ (b '' Set.Iio i) := by
  rw [← span_gramSchmidt_Iio, sub_eq_of_eq_add' (gramSchmidt_def'' ℝ b i)]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (subset_span ⟨j, ?_, rfl⟩)
  simpa using hj

private lemma gram_schmidt_sum_sq_bound {d : ℕ} (b : Fin d → E) (k : ℕ) :
    ∀ y ∈ span ℝ (b '' {j : Fin d | (j : ℕ) < k}), ∃ x ∈ span ℤ (b '' {j : Fin d | (j : ℕ) < k}),
      ‖y - x‖ ^ 2 ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin d => (j : ℕ) < k),
        ‖gramSchmidt ℝ b j‖ ^ 2) / 4 := by
  induction k with
  | zero =>
    intro y hy
    have hy0 : y = 0 := by simpa using hy
    exact ⟨0, zero_mem _, by simp [hy0]⟩
  | succ k ih =>
    by_cases hk : k < d
    · obtain ⟨i, hi⟩ : ∃ i : Fin d, (i : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
      have h_loc_4613 : {j : Fin d | (j : ℕ) < k + 1} = insert i {j : Fin d | (j : ℕ) < k} := by
        ext j; simp [Fin.ext_iff, hi]; omega
      have h_loc_17028 : {j : Fin d | (j : ℕ) < k} = Set.Iio i := by
        ext j; simp [Fin.lt_def, hi]
      have hfin : Finset.univ.filter (fun j : Fin d => (j : ℕ) < k + 1) =
          insert i (Finset.univ.filter (fun j : Fin d => (j : ℕ) < k)) := by
        ext j; simp [Fin.ext_iff, hi]; omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin d => (j : ℕ) < k) := by simp [hi]
      intro y hy
      rw [h_loc_4613, Set.image_insert_eq, Submodule.mem_span_insert] at hy
      obtain ⟨a, w, hw, rfl⟩ := hy
      set v := gramSchmidt ℝ b i with wed_100
      set m := round a with hm
      have hbv : b i - v ∈ span ℝ (b '' {j : Fin d | (j : ℕ) < k}) :=
          h_loc_17028 ▸ sub_gram_schmidt_mem_span b i
      have hu : w + (a - m) • (b i - v) ∈ span ℝ (b '' {j : Fin d | (j : ℕ) < k}) :=
        add_mem hw (smul_mem _ _ hbv)
      obtain ⟨x, hx, hle⟩ := ih _ hu
      refine ⟨m • b i + x, ?_, ?_⟩
      · rw [h_loc_4613, Set.image_insert_eq, Submodule.mem_span_insert]
        exact ⟨m, x, hx, rfl⟩
      · have hxR : x ∈ span ℝ (b '' {j : Fin d | (j : ℕ) < k}) :=
          Submodule.span_le_restrictScalars ℤ ℝ _ hx
        have h_loc_2977 : ⟪w + (a - m) • (b i - v) - x, (a - m) • v⟫_ℝ = 0 := by
          rw [real_inner_comm, real_inner_smul_left, wed_100,
            inner_gram_schmidt_eq_zero_of_mem_span_iio b i (h_loc_17028 ▸ sub_mem hu hxR), mul_zero]
        have heq : a • b i + w - (m • b i + x) = (w + (a - m) • (b i - v) - x) + (a - m) • v := by
          rw [← Int.cast_smul_eq_zsmul ℝ m (b i)]
          module
        have ha : (a - m) ^ 2 ≤ 1 / 4 := by
          have h1 := abs_sub_round a
          rw [← hm] at h1
          nlinarith [abs_nonneg (a - m), sq_abs (a - m)]
        have hsq : |a - m| * ‖v‖ * (|a - m| * ‖v‖) = (a - m) ^ 2 * ‖v‖ ^ 2 := by
          rw [← sq_abs (a - m)]; ring
        rw [heq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real h_loc_2977, hfin, Finset.sum_insert hnot,
          norm_smul, Real.norm_eq_abs, hsq]
        nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖v‖)]
    · have h_loc_4613 : {j : Fin d | (j : ℕ) < k + 1} = {j : Fin d | (j : ℕ) < k} := by
        ext j; have := j.isLt; simp; omega
      have hfin : Finset.univ.filter (fun j : Fin d => (j : ℕ) < k + 1) =
          Finset.univ.filter (fun j : Fin d => (j : ℕ) < k) := by
        ext j; have := j.isLt; simp; omega
      rw [h_loc_4613, hfin]
      exact ih

end

theorem linear_independence_norm_bound_3 : number_field_independence_condition_2 := by
  intro E _ _ d b _ y hy
  have hS : {j : Fin d | (j : ℕ) < d} = Set.univ := by ext j; simp
  have hF : Finset.univ.filter (fun j : Fin d => (j : ℕ) < d) = Finset.univ := by
    ext j; simp
  have h := gram_schmidt_sum_sq_bound b d y (by rwa [hS, Set.image_univ])
  rwa [hS, Set.image_univ, hF] at h

end w_arith.AllDegreesForm_1

namespace w_arith.AllDegreesForm_1
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_nearby_integer_combination {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) (ρ : ℝ)
    (hρ : ∀ y ∈ span ℝ (Set.range b), y ≠ 0 → lattice_vector_condition (span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) :
    ∀ x ∈ span ℝ (Set.range b), ∃ u ∈ span ℤ (Set.range b), ‖x - u‖ ≤ d * √d * ρ / 2 := by
  intro x hx
  obtain ⟨b', hb', h_loc_18832, hne_109⟩ := linear_independence_norm_bound_2 E d b hb
  have h_loc_21557 : span ℝ (Set.range b') = span ℝ (Set.range b) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), h_loc_18832, Submodule.span_span_of_tower]
  have h_loc_17569 : ∀ y ∈ span ℝ (Set.range b'), y ≠ 0 → lattice_vector_condition (span ℤ (Set.range b')) y → 1 ≤
      ρ * ‖y‖ := by
    rw [h_loc_21557, h_loc_18832]
    exact hρ
  have hgs := submodule_independence_bound E d b' ρ hb' hne_109 h_loc_17569
  obtain ⟨u, hu, hxu⟩ := linear_independence_norm_bound_3 E d b' hb' x (by rw [h_loc_21557]; exact hx)
  refine ⟨u, by rw [← h_loc_18832]; exact hu, ?_⟩
  have hc : 0 ≤ (d : ℝ) * ρ := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact (norm_nonneg _).trans (hgs ⟨0, hd⟩)
  have hsum : ∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2 ≤ d * ((d : ℝ) * ρ) ^ 2 := by
    calc ∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2 ≤ ∑ _i : Fin d, ((d : ℝ) * ρ) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hgs i) 2
      _ = d * ((d : ℝ) * ρ) ^ 2 := by simp
  have hR : 0 ≤ (d : ℝ) * √d * ρ / 2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hc]
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero]
  have hsq : (√(d : ℝ)) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  calc ‖x - u‖ ^ 2 ≤ (∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2) / 4 := hxu
    _ ≤ d * ((d : ℝ) * ρ) ^ 2 / 4 := by gcongr
    _ = ((d : ℝ) * √d * ρ / 2) ^ 2 := by rw [div_pow, mul_pow, mul_pow, mul_pow, hsq]; ring

end w_arith.AllDegreesForm_1

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Submodule
open scoped nonZeroDivisors Classical

variable {F : Type} [Field F] [NumberField F]

private def weighted_mixed_space_map (N : InfinitePlace F → ℝ) : mixedSpace F →ₗ[ℝ] euclidean.mixedSpace F :=
  (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.mulLeft ℝ ((fun w ↦ (N w.1)⁻¹, fun w ↦ ((N w.1)⁻¹ : ℂ)) : mixedSpace F)

private lemma norm_at_place_le_weighted_norm {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w)
    (w : InfinitePlace F)
    (x : mixedSpace F) : normAtPlace w x ≤ N w * ‖weighted_mixed_space_map N x‖ := by
  have hw := hN w
  rw [← div_le_iff₀' hw]
  by_cases hr : IsReal w
  · calc normAtPlace w x / N w = ‖(weighted_mixed_space_map N x).fst ⟨w, hr⟩‖ := by
          rw [normAtPlace_apply_of_isReal hr]
          simp [weighted_mixed_space_map, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(weighted_mixed_space_map N x).fst‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖weighted_mixed_space_map N x‖ := WithLp.norm_fst_le (x := weighted_mixed_space_map N x)
  · have hc := not_isReal_iff_isComplex.mp hr
    calc normAtPlace w x / N w = ‖(weighted_mixed_space_map N x).snd ⟨w, hc⟩‖ := by
          rw [normAtPlace_apply_of_isComplex hc]
          simp [weighted_mixed_space_map, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(weighted_mixed_space_map N x).snd‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖weighted_mixed_space_map N x‖ := WithLp.norm_snd_le (x := weighted_mixed_space_map N x)

private lemma card_fractional_ideal_basis (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Fintype.card (Free.ChooseBasisIndex ℤ I) = finrank ℚ F :=
  (finrank_eq_card_basis (basisOfFractionalIdeal F I)).symm

private def fractional_ideal_basis (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Basis (Fin (finrank ℚ F)) ℚ F :=
  (basisOfFractionalIdeal F I).reindex (Fintype.equivFinOfCardEq (card_fractional_ideal_basis I))

private lemma exp_neg_log_discriminant_le {a P : ℝ} (ha : 0 < a) (hP : a ≤ P) :
    Real.exp (-log_discriminant F) ≤ (P / (a * |(discr F : ℝ)|)) ^ (finrank ℚ F : ℝ)⁻¹ := by
  have hD : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h1 : Real.exp (-log_discriminant F) = |(discr F : ℝ)|⁻¹ ^ (finrank ℚ F : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hD), Real.log_inv, log_discriminant]
    congr 1; ring
  rw [h1]
  refine Real.rpow_le_rpow (inv_nonneg.mpr hD.le) ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc |(discr F : ℝ)|⁻¹ * (a * |(discr F : ℝ)|) = a := by field_simp
    _ ≤ P := hP

private theorem exists_fractional_ideal_approx (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {N : InfinitePlace F → ℝ}
    (hN : ∀ w, 0 < N w)
    (hnorm : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult)
    (x : mixedSpace F) : ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w,
      normAtPlace w (x - mixedEmbedding F u) ≤ degree_exponential_bound F * N w := by
  set d := finrank ℚ F
  set l := log_discriminant F
  set b : Fin d → euclidean.mixedSpace F := fun i ↦ scaled_mixed_embedding F N (fractional_ideal_basis I i)
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr finrank_pos
  have module_condition_of_valuation_and_aut : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hl := Real.exp_pos l
  have hli : LinearIndependent ℝ b :=
    linear_independent_scaled_mixed_embedding F N (fun w ↦ (hN w).ne') _ (fractional_ideal_basis I).linearIndependent
  have hlo_136 : span ℤ (Set.range b) =
      (span ℤ (Set.range (fractional_ideal_basis I))).map (scaled_mixed_embedding F N).toIntLinearMap := by
    rw [← span_image, ← Set.range_comp]; rfl
  have hsub : scaled_mixed_embedding F N '' (I : Set F) ⊆ span ℤ (Set.range b) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hlo_136]
    refine mem_map_of_mem ?_
    rw [fractional_ideal_basis, Basis.range_reindex]
    exact (mem_span_basisOfFractionalIdeal F).mpr hu
  have hI0 : (0 : ℝ) < ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := by
    have h0 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (𝓞 F)⁰ F)
    have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      fun h ↦ Units.ne_zero I (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h1)
  set ρ := Real.exp l / √(d : ℝ)
  have hρ : ∀ y ∈ span ℝ (Set.range b), y ≠ 0 → lattice_vector_condition (span ℤ (Set.range b)) y → 1 ≤
      ρ * ‖y‖ := by
    intro y _ hy0 h_loc_14963
    have h_loc_18424 : lattice_vector_condition (span ℤ (scaled_mixed_embedding F N '' (I : Set F))) y :=
      fun z hz ↦ h_loc_14963 z (span_le.mpr hsub hz)
    have key := scaled_lattice_vector_bound F I (Units.ne_zero I) N hN y hy0 h_loc_18424
    have parabolic_lie_automorphism_exp_of_nilpotent_ad := exp_neg_log_discriminant_le (F := F) hI0 hnorm
    calc (1 : ℝ) = ρ * (√(d : ℝ) * Real.exp (-l)) := by
          simp only [ρ, Real.exp_neg]; field_simp
      _ ≤ ρ * ‖y‖ := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ key) (by positivity)
          exact mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad module_condition_of_valuation_and_aut.le
  have hx : weighted_mixed_space_map N x ∈ span ℝ (Set.range b) := by
    rw [hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, euclidean.finrank])]
    exact mem_top
  obtain ⟨v, wed_100, hxv⟩ := exists_nearby_integer_combination _ hli ρ hρ _ hx
  rw [hlo_136] at wed_100
  obtain ⟨z, hz, rfl⟩ := wed_100
  rw [fractional_ideal_basis, Basis.range_reindex] at hz
  refine ⟨z, (mem_span_basisOfFractionalIdeal F).mp hz, fun w ↦ ?_⟩
  have hw := hN w
  have h_le_6169 : ‖weighted_mixed_space_map N (x - mixedEmbedding F z)‖ ≤ d * √(d : ℝ) * ρ / 2 := by
    rw [map_sub]; exact hxv
  have hr : (d : ℝ) * √(d : ℝ) * ρ / 2 = d * Real.exp l / 2 := by simp only [ρ]; field_simp
  have hc : (d : ℝ) * Real.exp l / 2 ≤ degree_exponential_bound F := by
    have h1 : (d : ℝ) ≤ d ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hl.le
    have h3 : 0 ≤ (d : ℝ) * Real.exp l := by positivity
    rw [degree_exponential_bound]
    show (d : ℝ) * Real.exp l / 2 ≤ 2 * (d : ℝ) ^ 2 * Real.exp l
    linarith
  calc normAtPlace w (x - mixedEmbedding F z) ≤ N w * ‖weighted_mixed_space_map N (x - mixedEmbedding F z)‖ :=
        norm_at_place_le_weighted_norm hN w _
    _ ≤ N w * (d * √(d : ℝ) * ρ / 2) := mul_le_mul_of_nonneg_left h_le_6169 hw.le
    _ ≤ degree_exponential_bound F * N w := by rw [hr, mul_comm]; exact mul_le_mul_of_nonneg_right hc hw.le

theorem number_field_independence_condition_holds : fractional_ideal_approximation_at_infinity := by
  intro F _ _ I N hI hN hnorm x
  exact exists_fractional_ideal_approx (Units.mk0 I hI) hN hnorm x

end w_arith.AllDegreesForm_1

end

namespace w_arith.AllDegreesForm_1
open NumberField Module NumberField.mixedEmbedding

private lemma degree_exponential_bound_pos_1 (F : Type) [Field F] [NumberField F] : 0 < degree_exponential_bound F := by
  unfold degree_exponential_bound
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity

theorem ideal_estimate_linear_independence : integral_basis_linear_independence_condition := by
  intro F _ _ I N hI hN hnorm
  set μ := degree_exponential_bound F
  have hμ : 0 < μ := degree_exponential_bound_pos_1 F
  obtain ⟨u, hu, h_loc_8553⟩ := number_field_independence_condition_holds F I N hI hN hnorm
    (mixedSpaceOfRealSpace (fun w => 2 * μ * N w))
  refine ⟨u, hu, fun w => ?_⟩
  have hx : normAtPlace w (mixedSpaceOfRealSpace (fun w => 2 * μ * N w)) = 2 * μ * N w :=
    normAtPlace_mixedSpaceOfRealSpace (by have := hN w; positivity)
  have hu' : normAtPlace w (mixedEmbedding F u) = w u := normAtPlace_apply w u
  have h1 := normAtPlace_add_le w
    (mixedSpaceOfRealSpace (fun w => 2 * μ * N w) - mixedEmbedding F u) (mixedEmbedding F u)
  have h2 := normAtPlace_add_le w (mixedSpaceOfRealSpace (fun w => 2 * μ * N w))
    (-(mixedSpaceOfRealSpace (fun w => 2 * μ * N w) - mixedEmbedding F u))
  rw [sub_add_cancel, hx, hu'] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, hx, normAtPlace_neg, hu'] at h2
  have := h_loc_8553 w
  constructor <;> linarith

end w_arith.AllDegreesForm_1

namespace w_arith.AllDegreesForm_1
open NumberField Module

theorem linear_independence_holds : integral_basis_independence_condition := by
  intro F _ _ a u hu
  have hu' : (u : F) ≠ 0 := by exact_mod_cast hu
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (u : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hN : ∀ w : InfinitePlace F, 0 < w (u : F) := fun w => w.pos_iff.mpr hu'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F,
      w (u : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, wed_100, h_loc_8553⟩ := number_field_independence_condition_holds F I (fun w => w (u : F)) hI0 hN hnorm
      (mixedEmbedding F (a : F))
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp wed_100
  refine ⟨c, fun w => ?_⟩
  have h := h_loc_8553 w
  rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
  simpa [Algebra.smul_def] using h

end w_arith.AllDegreesForm_1
