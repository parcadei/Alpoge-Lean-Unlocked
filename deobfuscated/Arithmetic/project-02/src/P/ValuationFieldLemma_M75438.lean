import P.ExistsFiniteEvalExpansion_M19701
import P.ValuedFamilyAppendLeft_M18270
import P.ValuedExtensionIndependence_M56810

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace weighted_genus_estimate

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem valued_family_smul {ρ : ℕ} {ν : V → ℝ≥0} {e : Fin ρ → V} (he : valued_family_condition b ν e) (i : Fin ρ) (z : Ω) :
    ν (z • e i) = b z := by
  have h := he (Pi.single i z)
  have hs : ∑ j, (Pi.single i z : Fin ρ → Ω) j • e j = z • e i := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  rw [hs] at h
  rw [h]
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.le_sup_of_le (Finset.mem_univ i) (by simp))
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

end weighted_genus_estimate

theorem valuation_field_lemma : valuation_trace_condition_1 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hs
    hd y hy
  classical
  have hpre := hP.model.pre
  have hR := o.transcendence_basis_specialization_step.rings L Ω F t hB E.X b S M hpre
  have h_loc_14091 := o.k.has_100
  have := hB.char
  have h2 : b.1 (2 : Ω) = 1 := by
    have h := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at h
  have h_loc_24491 : ∀ β (z : Ω), b.1 z ≤ 1 → algebraMap Ω F z ∈ M.Pol_101 β := fun β z hz =>
    ((hR.2 β).2.2.1 _).2 fun V hV _ => hV z hz
  have h_mem_110 : ∀ β, ∀ a ∈ M.Pol_101 β, ∀ a' ∈ M.Pol_101 β, a * a' ∈ M.Pol_101 β := fun β a ha a' ha' =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => mul_mem (hV a ha) (hV a' ha')
  have h_loc_23149 : ∀ β, ∀ a ∈ M.Pol_101 β, ∀ a' ∈ M.Pol_101 β, a - a' ∈ M.Pol_101 β := fun β a ha a' ha' =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => sub_mem (hV a ha) (hV a' ha')
  have h_loc_8365 : ∀ β (g : Fin ρ → F), (∀ j, g j ∈ M.Pol_101 β) → ∑ j, g j ∈ M.Pol_101 β := fun β g hg =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => sum_mem fun j _ => hV _ (hg j)
  have h_mem_1688 : ∀ j, η j ∈ E.X.R 2 0 := fun j => hE.span ▸ Submodule.subset_span ⟨j, rfl⟩
  have hw0 : ∀ i, w i ≠ 0 := by
    intro i h0
    have h1 : frame_valuation E.X 2 b.1 ((w i)⁻¹ • η i) = 1 := by simpa using weighted_genus_estimate.valued_family_smul hA.on i 1
    have h_loc_19828 : frame_valuation E.X 2 b.1 0 = 0 := by simpa using weighted_genus_estimate.valued_family_smul hA.on i 0
    rw [h0, inv_zero, zero_smul, h_loc_19828] at h1
    exact zero_ne_one h1
  have uniform_point_valuation_bound : ∀ i (z : Ω), frame_valuation E.X 2 b.1 (z • η i) = b.1 (z * w i) := by
    intro i z
    have h := weighted_genus_estimate.valued_family_smul hA.on i (z * w i)
    rwa [smul_smul, mul_assoc, mul_inv_cancel₀ (hw0 i), mul_one] at h
  have h_ne_zero_358 : ∀ j, la j ≠ 0 := fun j h0 => by
    have := hs.size j
    rw [h0, map_zero] at this
    exact absurd this (by simp)
  have h_loc_11455 : ∀ β ∈ P, la (io β) * w (io β) = ω := by
    intro β hβ
    have h := hs.node β hβ
    rw [hA.width β hβ, Algebra.smul_def, ← map_mul] at h
    exact (algebraMap Ω F).injective h
  have h_mem_2233 : ∀ j, (∃ β ∈ P, io β = j) ∨ (la j = 1 ∧ w j = 1) := by
    intro j
    by_cases h : ∃ β ∈ P, io β = j
    · exact Or.inl h
    · push_neg at h
      exact Or.inr ⟨hs.one j h, hA.one j h⟩
  have h_le_6320 : ∀ β ∈ P, b.1 ω ≤ 1 := by
    intro β hβ
    have h := (hk.pow β hβ).2
    have h1 : M.v (S.adj_100 β).1 (M.par β) ≤ 1 := (hpre.par β).1.2.2
    have h3 : b.1 ω ^ N ≤ 1 := h ▸ pow_le_one' h1 _
    exact (pow_le_one_iff_of_nonneg zero_le hN.ne').1 h3
  have h_le_7541 : ∀ j, b.1 (la j * w j) ≤ 1 := by
    intro j
    rcases h_mem_2233 j with ⟨β, hβ, rfl⟩ | ⟨h1, h_loc_21736⟩
    · rw [h_loc_11455 β hβ]; exact h_le_6320 β hβ
    · simp [h1, h_loc_21736]
  set η₂ : Fin ρ → F := fun j => la j • η j with hη₂
  have hind : LinearIndependent Ω η₂ := by
    have := hE.ind.units_smul (fun j => Units.mk0 (la j) (h_ne_zero_358 j))
    convert this using 1
    ext j
    simp [hη₂]
  have combine_arithmetic_bounds : ∀ j, η₂ j ∈ local_section_fibre E.X b.1 M P ω := by
    intro j
    refine ⟨Submodule.smul_mem _ _ (h_mem_1688 j), (uniform_point_valuation_bound j (la j)).le.trans (h_le_7541 j), fun β hβ => ?_⟩
    obtain ⟨a, ha, a', ha', wed_100⟩ := hA.value β hβ j
    have hw' : algebraMap Ω F (w j) ≠ 0 := (map_ne_zero _).2 (hw0 j)
    refine ⟨if j = io β then la j * w j else 0, ?_, algebraMap Ω F (la j * w j) * a,
      h_mem_110 _ _ (h_loc_24491 _ _ (h_le_7541 j)) _ ha, algebraMap Ω F (la j * w j) * a', h_mem_110 _ _ (h_loc_24491 _ _ (h_le_7541 j)) _ ha', ?_⟩
    · split_ifs with hj
      · subst hj; rw [h_loc_11455 β hβ]
      · simp
    · have e1 : η₂ j * M.gen E.X β ^ 2 - algebraMap Ω F (if j = io β then la j * w j else 0) =
          algebraMap Ω F (la j * w j) * ((w j)⁻¹ • η j * M.gen E.X β ^ 2 - if j = io β then 1 else 0) := by
        simp only [hη₂, Algebra.smul_def, map_mul, map_inv₀]
        split_ifs <;> simp only [map_mul, map_zero, sub_zero] <;> field_simp <;> ring
      rw [e1, wed_100]
      ring
  have hcov : ∀ q ∈ local_section_fibre E.X b.1 M P ω, ∃ exists_continuous_polynomial_divided_difference : Fin ρ → Ω, (∀ i, b.1 (exists_continuous_polynomial_divided_difference i) ≤ 1) ∧ q = ∑ i, exists_continuous_polynomial_divided_difference i • η₂ i := by
    rintro q ⟨hq, hn, h_mem_1049⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (show q ∈ Submodule.span Ω (Set.range η)
      by rw [hE.span]; exact hq)
    have hsum : ∑ i, a i • η i = ∑ i, (a i * w i) • ((w i)⁻¹ • η i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hw0 i), mul_one]
    have hb1 : ∀ i, b.1 (a i * w i) ≤ 1 := fun i => by
      have h := hA.on (fun i => a i * w i)
      rw [← hsum] at h
      exact (Finset.le_sup (f := fun i => b.1 (a i * w i)) (Finset.mem_univ i)).trans (h ▸ hn)
    have hai : ∀ i, b.1 (a i) ≤ b.1 (la i) := by
      intro i
      rcases h_mem_2233 i with ⟨β, hβ, rfl⟩ | ⟨h1, h_loc_21736⟩
      ·
        obtain ⟨e, he, a1, harnack_imaginary_part, a2, polynomial_differentiation, h_loc_5649⟩ := h_mem_1049 β hβ
        choose A1 hA1 A2 hA2 wed_100 using fun j => hA.value β hβ j
        set α : Fin ρ → Ω := fun j => a j * w j with hα
        have h_loc_22788 : ∀ j, algebraMap Ω F (α j) ∈ M.Pol_101 β := fun j => h_loc_24491 β _ (hb1 j)
        have parabolic_lie_automorphism_exp_of_nilpotent_ad : (∑ i, a i • η i) * M.gen E.X β ^ 2 - algebraMap Ω F (α (io β)) =
            M.par β * ∑ j, algebraMap Ω F (α j) * A1 j + M.par (S.adj_100 β) * ∑ j, algebraMap Ω F (α j) * A2 j := by
          have e1 : (∑ i, a i • η i) * M.gen E.X β ^ 2 =
              ∑ j, algebraMap Ω F (α j) * ((w j)⁻¹ • η j * M.gen E.X β ^ 2) := by
            rw [hsum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hα, Algebra.smul_def, map_mul]
            ring
          have e2 : algebraMap Ω F (α (io β)) = ∑ j, algebraMap Ω F (α j) * (if j = io β then 1 else 0) := by
            simp [mul_ite]
          rw [e1, e2, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_sub, wed_100 j]
          ring
        have hd : algebraMap Ω F (α (io β) - e) = M.par β * (a1 - ∑ j, algebraMap Ω F (α j) * A1 j) +
            M.par (S.adj_100 β) * (a2 - ∑ j, algebraMap Ω F (α j) * A2 j) := by
          rw [map_sub]
          linear_combination h_loc_5649 - parabolic_lie_automorphism_exp_of_nilpotent_ad
        have hbe : b.1 (α (io β) - e) ≤ 1 :=
          (Valuation.map_sub _ _ _).trans (max_le (hb1 _) (he.trans (h_le_6320 β hβ)))
        obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, -, -, -, -, hiff, -⟩ :=
          o.mean L Ω F t hB E.X b S M hpre β (hP.sub hβ) (w (io β)) (hA.width β hβ)
        have hm := (hiff _ (h_loc_24491 β _ hbe)).1 ⟨_, h_loc_23149 β _ harnack_imaginary_part _ (h_loc_8365 β _ fun j => h_mem_110 β _ (h_loc_22788 j) _ (hA1 j)),
          _, h_loc_23149 β _ polynomial_differentiation _ (h_loc_8365 β _ fun j => h_mem_110 β _ (h_loc_22788 j) _ (hA2 j)), hd⟩
        rw [mixed_anticommutator_eq_scaled_delta.constant_mem_and_eval h_loc_14091.intermediate_field_polynomial_condition_holds_6 h_loc_14091.to_add_valuation_1 h_loc_14091.field_algebra_condition h_loc_14091.field_extension_condition_31,
          y2.constant_mem_and_eval h_loc_14091.intermediate_field_polynomial_condition_holds_6 h_loc_14091.to_add_valuation_1 h_loc_14091.field_algebra_condition h_loc_14091.field_extension_condition_31, ← two_mul, map_mul, h2, one_mul] at hm
        have h_loc_7621 : b.1 (w (io β)) ≤ b.1 ω := by
          rw [← h_loc_11455 β hβ, map_mul]
          exact le_mul_of_one_le_left zero_le (hs.size _)
        have h_le_7702 : b.1 (α (io β)) ≤ b.1 ω := by
          have : α (io β) = (α (io β) - e) + e := by ring
          rw [this]
          exact (Valuation.map_add _ _ _).trans (max_le (hm.trans h_loc_7621) he)
        have h_loc_10126 : 0 < b.1 (w (io β)) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hw0 _))
        rw [← h_loc_11455 β hβ, hα] at h_le_7702
        simp only [map_mul] at h_le_7702
        exact le_of_mul_le_mul_right h_le_7702 h_loc_10126
      · have := hb1 i
        rw [h_loc_21736, mul_one] at this
        rw [h1, map_one]
        exact this
    refine ⟨fun i => a i / la i, fun i => ?_, ?_⟩
    · rw [map_div₀]
      exact div_le_one_of_le₀ (hai i) zero_le
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hη₂, smul_smul, div_mul_cancel₀ _ (h_ne_zero_358 i)]
  have h_loc_1051 : valued_family_condition b.1 (affine_relation_bifiltration_transfer b.1 (local_section_fibre E.X b.1 M P ω)) η₂ :=
    invariant_spanning_basis_change.valued_family_condition_of_bounded_span b.1 _ η₂ hind combine_arithmetic_bounds hcov
  have h_loc_13980 : Submodule.span Ω (Set.range η₂) = E.X.R 2 0 := by
    rw [← hE.span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨j, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      have : η j = (la j)⁻¹ • η₂ j := by simp [hη₂, smul_smul, inv_mul_cancel₀ (h_ne_zero_358 j)]
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  set ν := affine_relation_bifiltration_transfer b.1 (local_section_fibre E.X b.1 M P ω) with hν
  set μ : F → ℝ≥0 := ν ⊔ fun q => Finset.univ.sup fun a => b.1 (ξ a q) with hμ
  have hN := o.k.valuation_group_data.norm Ω F Ω b.1
  have h1 : PeriodPairCorrespondence b.1 ν (E.X.R 2 0) := ⟨ρ, η₂, h_loc_13980, h_loc_1051⟩
  have h2' : PeriodPairCorrespondence b.1 μ (E.X.R 2 0) :=
    valuation_compatibility_2.period_pair_correspondence_sup (o.k.valuation_group_data.norm Ω (F × (Fin r → Ω)) Ω b.1) h_loc_1051 h_loc_13980 ξ
  obtain ⟨r', e, cc, lie_weight_generator, h_loc_10055, h_arg_14700, h_loc_14014⟩ := hN.common ν μ _ h1 h2'
  obtain rfl : ρ = r' := (PeriodPairCorrespondence.linear_independent_smul_generator h_loc_1051 h_loc_13980).symm.trans (PeriodPairCorrespondence.linear_independent_smul_generator h_loc_10055 lie_weight_generator)
  have hmem : ∀ i, cc i • e i ∈ Submodule.span Ω (Set.range η₂) := fun i => by
    rw [h_loc_13980, ← lie_weight_generator]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  choose m hm using fun i => valued_family_condition.mem_span_of_valuation_tests (e := η₂) _ (hmem i)
  have hcc : ∀ i, cc i ≠ 0 := fun i h0 => by
    have h3 := h_arg_14700.apply i
    rw [h0, zero_smul, h_arg_14700.map_zero_1] at h3
    exact zero_ne_one h3
  have dif_105 : b.1 (Matrix.det (m : Matrix (Fin ρ) (Fin ρ) Ω)) = ∏ i, b.1 (cc i) := by
    have h3 := hN.log_derivative_eq_derivative_mul_inv_prod ν ρ η₂ m h_loc_1051
    have h4 := hN.log_derivative_eq_derivative_mul_inv_prod ν ρ e (Matrix.diagonal cc) h_loc_10055
    have h5 : (fun i => ∑ j, Matrix.diagonal cc i j • e j) = fun i => ∑ j, m i j • η₂ j := by
      funext i
      rw [← hm i]
      simp [Matrix.diagonal_apply, ite_smul]
    rw [← h3, ← h5, h4, Matrix.det_diagonal, map_prod]
  have h_loc_2247 : Matrix.det (m : Matrix (Fin ρ) (Fin ρ) Ω) ≠ 0 := fun h0 => by
    have h3 : ∏ i, b.1 (cc i) = 0 := by rw [← dif_105, h0, map_zero]
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h3
    exact hcc i ((Valuation.zero_iff _).1 hi)
  have h_loc_12342 : Matrix.det (Matrix.diagonal la) ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ => h_ne_zero_358 j
  obtain ⟨hc1, uniform_points_of_dehomogenization⟩ := hd.exists_uniformization_lattice
  have height_bihomogeneous_le : Set.range (Matrix.diagonal la) = Set.range fun j : Fin ρ => (Pi.single j (la j) : Fin ρ → Ω) := by
    congr 1
    funext j i
    simp [Matrix.diagonal_apply, Pi.single_apply, eq_comm]
  have h_le_8286 : Submodule.span b.1.integer (eval_sum_smul_basis d : Set (Fin ρ → Ω)) =
      Submodule.span b.1.integer (Set.range (Matrix.diagonal la)) := by
    rw [uniform_points_of_dehomogenization, Submodule.span_insert_zero, height_bihomogeneous_le]
  refine ⟨Matrix.diagonal la, Matrix.of m * Matrix.diagonal la, fun v wed_100 => ?_, fun j => ⟨?_, fun a => ?_⟩, ?_, ?_⟩
  · obtain ⟨i₀, hi₀, -⟩ := Finset.mem_image.1 (show (0 : Fin ρ → Ω) ∈ eval_sum_smul_basis d from by
      have : (0 : Fin ρ → Ω) ∈ (eval_sum_smul_basis d : Set (Fin ρ → Ω)) := uniform_points_of_dehomogenization ▸ Set.mem_insert _ _
      exact this)
    have := wed_100 i₀ hi₀
    rw [hc1 i₀ hi₀, one_smul, h_le_8286] at this
    exact this
  · intro i hi
    rw [hc1 i hi, one_smul, h_le_8286]
    have hint : ∀ l, b.1 (m j l) ≤ 1 := fun l => by
      have h7 : ν (cc j • e j) ≤ 1 := le_sup_left.trans (h_arg_14700.apply j).le
      have h_loc_9582 : ν (∑ i, m j i • η₂ i) = Finset.univ.sup fun i => b.1 (m j i) := h_loc_1051 (m j)
      rw [hm j, h_loc_9582] at h7
      exact (Finset.le_sup (f := fun l => b.1 (m j l)) (Finset.mem_univ l)).trans h7
    have hrw : (Matrix.of m * Matrix.diagonal la) j =
        ∑ l, (⟨m j l, hint l⟩ : b.1.integer) • Matrix.diagonal la l := by
      ext x
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply]
      rfl
    rw [hrw]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have h7 : b.1 (ξ a (cc j • e j)) ≤ 1 :=
      (le_sup_of_le_right (Finset.le_sup (f := fun a => b.1 (ξ a (cc j • e j))) (Finset.mem_univ a))).trans
        (h_arg_14700.apply j).le
    convert h7 using 2
    rw [hm j, map_sum]
    simp only [Matrix.mulVec, dotProduct, hE.filtered_piece_le_homogeneous_image, map_smul, smul_eq_mul, hη₂, Matrix.mul_diagonal, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · rw [Matrix.det_mul]
    exact mul_ne_zero h_loc_2247 h_loc_12342
  · rw [Matrix.det_mul, map_mul, show (Matrix.of m).det = Matrix.det m from rfl,
      val_131 ((Valuation.ne_zero_iff b.1).2 h_loc_2247) ((Valuation.ne_zero_iff b.1).2 h_loc_12342),
      add_sub_cancel_right, dif_105, log_prod_1 _ _ fun i _ => (Valuation.ne_zero_iff b.1).2 (hcc i), ← h_loc_14014]
    exact hy

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale
