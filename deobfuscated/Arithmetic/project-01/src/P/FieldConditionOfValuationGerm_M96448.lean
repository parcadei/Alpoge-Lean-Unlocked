import P.UniformHypersurfaceHypotheses_M11232
import P.ExistsRightInverseMinorBound_M30568

noncomputable section

open Matrix IntermediateField Set UniformBounds_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J

namespace ProjectiveVarieties_1.K

open bounded_integral_relation_of_rational in
theorem field_condition_of_valuation_germ : UniformHypersurfaceHypotheses → PolynomialReconstructionConditions → domination_or_nonnegative_separator → exists_normalized_nonarchimedean_extension → Germ → repeated_integral_tuple_data_nonempty := by
  intro o analytic_estimate_of_homogeneous_cone sum_mul_vec_smul weighted_projectors_mul_inverse exists_congruent_lift_of_small_coordinates k E _ _ _ _ n q z D y μ a mem_of_iterate_smul_relation l x al
  obtain ⟨𝒜, h1, h2, h3, h4⟩ := analytic_estimate_of_homogeneous_cone k E n q z D y μ a mem_of_iterate_smul_relation
  choose u i hd using fun p : 𝒜 => h1 p.1 p.2
  have group_action_of_lie_data : ∀ {S : ValuationSubring E → Prop}, {O ∈ 𝒜 | S O}.Finite → {p : 𝒜 | S p.1}.Finite := fun h =>
    (h.preimage Subtype.val_injective.injOn).subset fun p hp => ⟨p.2, hp⟩
  have hf : ∀ f, {p : 𝒜 | f ∉ p.1}.Finite := fun f => group_action_of_lie_data (h2 f)
  have fa : ∀ {m : ℕ} (y : Fin m → E), {p : 𝒜 | ¬ ∀ j, y j ∈ p.1}.Finite := fun y =>
    (finite_iUnion fun j => hf (y j)).subset fun p hp => by simpa using hp
  obtain ⟨ord, t, Γ, H, K, ho, ht', hΓ, hH, hK, H0, un, definable_vector_combination⟩ := valuation_estimate_of_local_coordinates o.exists_homogeneous_of_bounded_polynomial o.dvd_of_frequently_pow_dvd o.finite_bound_of_analytic_condition o.norm_kronecker_eq_mul a (fun p : 𝒜 => p.1) u i hd hf (group_action_of_lie_data h3)
    (fun p => μ p.1) ((fa y).subset fun p hp hn => hp (mem_of_iterate_smul_relation.2.1 _ hn)) x al
  rcases sum_mul_vec_smul 𝒜 Γ H K H0 un with ⟨N, is_compatible_lie_extension, γ, m, le⟩ | ⟨w, wei_121, h_mem_1623, weyl_element_anticommutes_cartan, wK⟩
  · obtain ⟨g, symmetric_shear_conjugation, hg⟩ := definable_vector_combination N γ m le
    exact .inl ⟨N, is_compatible_lie_extension, g, symmetric_shear_conjugation, exi_138 fun j => h4 N _ fun O hO π hπ => hg j ⟨O, hO⟩ π hπ⟩
  refine .inr ?_
  have exists_monic_division_degree_bound := fun p : 𝒜 => o.dvd_of_frequently_pow_dvd k E a.fg _ p.1 (u p) (i p) (hd p).1
  choose v nonarchimedean_sum_le_one_mul hπ wed_100 using fun p : {p : 𝒜 // 0 < w p} =>
    weighted_projectors_mul_inverse E (AlgebraicClosure E) p.1.1 (u p.1 (i p.1)) (w p.1) (exists_monic_division_degree_bound p.1).1.1 (hd p.1).2 p.2
  choose F ξ hg using fun p : {p : 𝒜 // 0 < w p} =>
    exists_congruent_lift_of_small_coordinates k E (AlgebraicClosure E) n (μ p.1.1) p.1.1 (u p.1) (i p.1) (v p) a.fg (hd p.1).1 (hd p.1).2 (nonarchimedean_sum_le_one_mul p) (wed_100 p)
  have diagonal_exponent_le_add_one : ∀ p, ∀ b ∈ p.1.1, v p (algebraMap E (AlgebraicClosure E) b) ≤ 1 := fun p b hb => by
    have := (wed_100 p b 1).2 (by rw [map_one]; exact (p.1.1.valuation_le_one_iff _).2 hb)
    rwa [map_one, map_one] at this
  have h_loc_20384 : ∀ {S : 𝒜 → Prop}, {p | S p}.Finite → {p : {p : 𝒜 // 0 < w p} | S p.1}.Finite := fun h =>
    h.preimage Subtype.val_injective.injOn
  let A : NonarchimedeanPlaceFamily E (AlgebraicClosure E) :=
    { P := {p : 𝒜 // 0 < w p}
      e := fun _ => algebraMap E _
      v := v
      nonarchimedean_sum_le_one_mul := nonarchimedean_sum_le_one_mul
      nat := fun p c c0 => by
        have h_loc_2249 : (c : k) ≠ 0 := Nat.cast_ne_zero.2 c0
        have e : p.1.1.valuation (algebraMap k E c) = p.1.1.valuation 1 := by
          rw [map_one]
          exact val_100 ((map_ne_zero _).2 h_loc_2249) ((exists_monic_division_degree_bound p.1).1.2 _) (by rw [← map_inv₀]; exact (exists_monic_division_degree_bound p.1).1.2 _)
        have := le_antisymm ((wed_100 p _ _).2 e.le) ((wed_100 p _ _).2 e.ge)
        rwa [map_natCast, map_natCast, map_one, map_one] at this
      fin := fun b => (h_loc_20384 (hf b)).subset fun p hp hb => absurd (diagonal_exponent_le_add_one p b hb) (not_le.2 hp)
      prod := fun b exi_122 => by
        obtain ⟨γ, m, hγ⟩ := hΓ b exi_122
        have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (v p (algebraMap E (AlgebraicClosure E) b)) = -(w p.1 * γ p.1) := fun p => by
          rw [(ho p.1).log_abs_eq_neg_weight_mul_ord (hπ p) (wed_100 p) exi_122, hγ, Rat.cast_intCast]
        rw [finsum_congr e, finsum_neg_distrib, pointwise_sum_mem w wei_121, h_mem_1623 γ m, neg_zero] }
  let X : LocalGermData k (AlgebraicClosure E) n μ := ⟨A, fun p => p.1.1, F, ξ, fun _ => rfl, hg⟩
  have dl : ∀ p : {p : 𝒜 // 0 < w p}, (X.co z p).det ≠ 0 ∧ Real.log (v p (X.co z p).det) = -(w p.1 * K p.1) := fun p => by
    obtain ⟨u', i', D', s, d', h', a', hA, -, hs⟩ := (hg p).frame
    have := valuation_extension_order o.exists_homogeneous_of_bounded_polynomial o.dvd_of_frequently_pow_dvd o.finite_bound_of_analytic_condition a (hd p.1).1 (ho p.1) (hπ p) (wed_100 p) d' h' a' (A := X.co z p) (fun j b => hA j (z b)) hs
    refine ⟨this.1, this.2.trans ?_⟩
    rw [hK]; push_cast; rfl
  refine ⟨X, ⟨fun p => (dl p).1, (h_loc_20384 ((fa z).union K.support.finite_toSet)).subset fun p hp => ?_⟩, ?_, ?_⟩
  · by_contra hn
    have n1 : ∀ j, z j ∈ p.1.1 := not_not.1 fun h => hn (.inl h)
    have power_growth_estimate_of_le_pow : K p.1 = 0 := Finsupp.notMem_support_iff.1 fun h => hn (.inr h)
    refine hp ⟨fun j b => ((hg p).keep j _ ((hg p).sub (z b))).2 (diagonal_exponent_le_add_one p _ (n1 b)), ?_⟩
    have e := (dl p).2
    rw [power_growth_estimate_of_le_pow, Rat.cast_zero, mul_zero, neg_zero] at e
    exact Real.eq_one_of_pos_of_log_eq_zero ((v p).pos (dl p).1) e
  · have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (⨆ j, v p (algebraMap E (AlgebraicClosure E) (SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer x j))) = w p.1 * H p.1 :=
      fun p => by
        rw [valuation_sup_of_compatible_extension (ht' p.1) (wed_100 p), (ho p.1).log_abs_eq_neg_weight_mul_ord (hπ p) (wed_100 p) (homogeneous_component_total_degree_ne_zero (ht' p.1)), hH]
        push_cast; ring
    exact (finsum_congr e).trans ((pointwise_sum_mem w wei_121 H).trans weyl_element_anticommutes_cartan)
  · have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (isi_100 (v p) (X.co z p * (1 : Matrix (Fin n) (Fin n) E).map
        (algebraMap E (AlgebraicClosure E)))) = -(w p.1 * K p.1) := fun p => by
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
        ((o.loc _ (Fin n) (Fin n) Unit (v p) (nonarchimedean_sum_le_one_mul p)).1 1 (X.co z p) 1).2.2.2 id (fun j hj => absurd ⟨j, rfl⟩ hj), submatrix_id_id]
      exact (dl p).2
    refine le_trans (le_of_eq ?_) wK
    refine (congrArg Neg.neg (finsum_congr e)).trans ?_
    rw [finsum_neg_distrib, neg_neg, pointwise_sum_mem w wei_121]

end ProjectiveVarieties_1.K
