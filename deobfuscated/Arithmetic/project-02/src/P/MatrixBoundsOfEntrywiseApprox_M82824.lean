import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

namespace local_bound_of_norm_estimates_holds

def select_real_index {s : ℕ} (g : Fin s → ℝ) (i₀ : Fin s) : Fin s :=
  (Finset.univ.exists_min_image g ⟨i₀, Finset.mem_univ _⟩).choose

theorem argmin_le_1 {s : ℕ} (g : Fin s → ℝ) (i₀ l : Fin s) : g (select_real_index g i₀) ≤ g l :=
  (Finset.univ.exists_min_image g ⟨i₀, Finset.mem_univ _⟩).choose_spec.2 l (Finset.mem_univ _)

theorem inf_eq_argmin {s : ℕ} (g : Fin s → ℝ) (i₀ : Fin s) : ⨅ l, g l = g (select_real_index g i₀) := by
  have : Nonempty (Fin s) := ⟨i₀⟩
  exact le_antisymm (ciInf_le (Set.finite_range g).bddBelow _) (le_ciInf fun l => argmin_le_1 g i₀ l)

def pre (E : Type) [Field E] [Algebra E base_field] (a : base_field) : E :=
  if h : GeneratedFunctionAlgebra E a then h.choose else 0

theorem up_pre {E : Type} [Field E] [Algebra E base_field] {a : base_field} (h : GeneratedFunctionAlgebra E a) :
    up (pre E a) = a := by
  unfold pre; rw [dif_pos h]; exact h.choose_spec

theorem algebra_map_pre {E : Type} [Field E] [Algebra E base_field] {a : base_field} (h : GeneratedFunctionAlgebra E a) :
    algebraMap E base_field (pre E a) = a :=
  up_pre h

section

variable {K : Type} [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K]

theorem place_bound_const_mul (hC : Bou_101) (P : Place_1 base_field K) {n : ℤ} (c : base_field) {a : K} (h : P.finrank_le_sum_local_contributions n a) :
    P.finrank_le_sum_local_contributions n (algebraMap base_field K c * a) := by
  by_cases hc : c = 0
  · left; simp [hc]
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have hc' : algebraMap base_field K c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  rw [hC.intermediate_field_polynomial_condition_holds_6 base_field K P _ _ hc' ha, hC.field_algebra_condition base_field K P c hc, zero_add]
  exact h

theorem transfer_of_surjective_reindexing (hC : Bou_101) (P : Place_1 base_field K) {a : K} {c : base_field}
    (h : P.finrank_le_sum_local_contributions 1 (a - algebraMap base_field K c)) : P.val a = c := by
  have hex : ∃ c : base_field, P.finrank_le_sum_local_contributions 1 (a - algebraMap base_field K c) := ⟨c, h⟩
  have h' := hex.choose_spec
  have wed_100 : P.val a = hex.choose := by unfold Place_1.val; rw [dif_pos hex]
  rw [wed_100]
  by_contra eva_108
  have hd : P.finrank_le_sum_local_contributions 1 (algebraMap base_field K (hex.choose - c)) := by
    have := hC.to_add_valuation_1 base_field K P 1 _ _ h (place_bound_const_mul hC P (-1) h')
    convert this using 1
    simp only [map_sub, map_neg, map_one]
    ring
  have hne' : hex.choose - c ≠ 0 := sub_ne_zero.mpr eva_108
  rcases hd with hd | hd
  · exact hne' ((map_eq_zero _).mp hd)
  · rw [hC.field_algebra_condition base_field K P _ hne'] at hd
    omega

theorem place_val_linear_combination (hC : Bou_101) (P : Place_1 base_field K) {r : ℕ} (c : Fin r → base_field) (f : Fin r → K)
    (hf : ∀ j, P.finrank_le_sum_local_contributions 0 (f j)) : P.val (∑ j, c j • f j) = ∑ j, c j * P.val (f j) := by
  apply transfer_of_surjective_reindexing hC P
  have e : ∑ j, c j • f j - algebraMap base_field K (∑ j, c j * P.val (f j)) =
      ∑ j, algebraMap base_field K (c j) * (f j - algebraMap base_field K (P.val (f j))) := by
    simp only [map_sum, map_mul, Algebra.smul_def, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact Finset.sum_induction _ (P.finrank_le_sum_local_contributions 1) (fun x y hx hy => hC.to_add_valuation_1 base_field K P 1 x y hx hy)
    (Or.inl rfl) fun j _ => place_bound_const_mul hC P (c j) (hC.field_extension_condition_31 base_field K P (f j) (hf j))

end

section

variable {K E : Type} [Field K] [Algebra base_field K] [Field E] [Algebra E base_field] (v : E → ℝ)
  (X : Frame base_field K) {s N : ℕ} (b : Fin s → base_field) (w : ℕ) {r : ℕ} (f : Fin r → K)

def mab_100 (Q : {Q : Place_1 base_field K // frame_place_condition X b N Q}) : Fin s :=
  select_real_index (fun l => v (pre E (Q.1.val X.x) - pre E (b l))) Q.2.2.choose

def exists_uniform_residue_bound (i : Fin r) (Q : {Q : Place_1 base_field K // frame_place_condition X b N Q}) : E :=
  pre E (Q.1.val (f i)) * (pre E (Q.1.val X.x) - pre E (b (mab_100 v X b Q))) ^ w

theorem matrix_approximation_identity (Q : Fin r → {Q : Place_1 base_field K // frame_place_condition X b N Q}) :
    (Matrix.of fun i j => exists_uniform_residue_bound v X b w f i (Q j)).det =
      (∏ j, (pre E ((Q j).1.val X.x) - pre E (b (mab_100 v X b (Q j)))) ^ w) *
        (Matrix.of fun i j => pre E ((Q j).1.val (f i))).det := by
  rw [← Matrix.det_mul_row]
  congr 1
  ext i j
  simp [exists_uniform_residue_bound, mul_comm]

theorem inf_distance_eq_restricted_valuation (v' : AbsoluteValue base_field ℝ) (hv' : ∀ a, v' (up a) = v a)
    (hb : ∀ l, GeneratedFunctionAlgebra E (b l)) (Q : {Q : Place_1 base_field K // frame_place_condition X b N Q})
    (hx : GeneratedFunctionAlgebra E (Q.1.val X.x)) :
    ⨅ l, v' (Q.1.val X.x - b l) = v (pre E (Q.1.val X.x) - pre E (b (mab_100 v X b Q))) := by
  have hg : ∀ l, v' (Q.1.val X.x - b l) = v (pre E (Q.1.val X.x) - pre E (b l)) := fun l => by
    rw [← hv']
    congr 1
    simp only [up, map_sub]
    exact (congrArg₂ (· - ·) (up_pre hx) (up_pre (hb l))).symm
  simp only [hg]
  exact inf_eq_argmin _ _

theorem absolute_value_extension_bound_6 (v : AbsoluteValue E ℝ) (v' : AbsoluteValue base_field ℝ) (hv' : ∀ a, v' (up a) = v a)
    (hb : ∀ l, GeneratedFunctionAlgebra E (b l)) (hx : ∀ Q : {Q : Place_1 base_field K // frame_place_condition X b N Q}, GeneratedFunctionAlgebra E (Q.1.val X.x))
    (hfv : ∀ Q : {Q : Place_1 base_field K // frame_place_condition X b N Q}, ∀ i, GeneratedFunctionAlgebra E (Q.1.val (f i)))
    (Q : Fin r → {Q : Place_1 base_field K // frame_place_condition X b N Q}) :
    frame_local_height v' X b w f (fun j => (Q j).1) = v (Matrix.of fun i j => exists_uniform_residue_bound v X b w f i (Q j)).det := by
  have hM : (Matrix.of fun i j => (Q j).1.val (f i)) =
      (algebraMap E base_field).mapMatrix (Matrix.of fun i j => pre E ((Q j).1.val (f i))) := by
    ext i j
    simp [up_pre (hfv _ _)]
  unfold frame_local_height
  rw [matrix_approximation_identity, map_mul, map_prod, hM, ← RingHom.map_det, hv', mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, inf_distance_eq_restricted_valuation v X b v' hv' hb (Q j) (hx (Q j))]

end

end local_bound_of_norm_estimates_holds

theorem local_bound_of_norm_estimates_holds : local_bound_of_norm_estimates := by
  intro hC h_ne_zero_828 hG h_loc_21030 N₀ N w K _ _ _ X s b hB exists_weighted_homogeneous_monic_relation hN hw r f hli hf
  obtain ⟨hfin, hsep⟩ := hG N₀ N w K X s b hB exists_weighted_homogeneous_monic_relation hN hw
  obtain ⟨Q₀, h_monic_37, h_ne_zero_1236⟩ := hsep r f hli hf
  have : Finite {Q : Place_1 base_field K // frame_place_condition X b N Q} := hfin.to_subtype
  refine ⟨hfin.toFinset.biUnion
    (fun Q => insert (Q.val X.x) (Finset.univ.image fun i => Q.val (f i)))
    ∪ Finset.univ.image b, ?_⟩
  intro E _ _ _ int_109
  have hb : ∀ l, GeneratedFunctionAlgebra E (b l) := fun l =>
    int_109 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have hx : ∀ Q : {Q : Place_1 base_field K // frame_place_condition X b N Q}, GeneratedFunctionAlgebra E (Q.1.val X.x) := fun Q =>
    int_109 _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨Q.1, hfin.mem_toFinset.mpr Q.2, Finset.mem_insert_self _ _⟩))
  have hfv : ∀ Q : {Q : Place_1 base_field K // frame_place_condition X b N Q}, ∀ i, GeneratedFunctionAlgebra E (Q.1.val (f i)) := fun Q i =>
    int_109 _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Q.1, hfin.mem_toFinset.mpr Q.2,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩))
  let Q₁ : Fin r → {Q : Place_1 base_field K // frame_place_condition X b N Q} := fun j => ⟨Q₀ j, (h_monic_37 j).1⟩
  have h_le_2281 : (Matrix.of fun i j => local_bound_of_norm_estimates_holds.pre E ((Q₁ j).1.val (f i))).det ≠ 0 := by
    intro h
    apply h_ne_zero_1236
    have e : (Matrix.of fun i j => (Q₀ j).val (f i)) =
        (algebraMap E base_field).mapMatrix
          (Matrix.of fun i j => local_bound_of_norm_estimates_holds.pre E ((Q₁ j).1.val (f i))) := by
      ext i j
      exact (local_bound_of_norm_estimates_holds.algebra_map_pre (hfv (Q₁ j) i)).symm
    rw [e, ← RingHom.map_det, h, map_zero]
  have hc : ∀ j l, local_bound_of_norm_estimates_holds.pre E ((Q₁ j).1.val X.x) - local_bound_of_norm_estimates_holds.pre E (b l) ≠ 0 := by
    intro j l h
    apply (h_monic_37 j).2
    refine ⟨l, ?_⟩
    have e := congrArg (algebraMap E base_field) h
    rw [map_sub, local_bound_of_norm_estimates_holds.algebra_map_pre (hx _), local_bound_of_norm_estimates_holds.algebra_map_pre (hb l), map_zero, sub_eq_zero] at e
    exact e.symm
  have hvol : ∀ v' : AbsoluteValue base_field ℝ, weighted_coordinate_height v' X b N w f =
      ⨆ Q : Fin r → {Q : Place_1 base_field K // frame_place_condition X b N Q}, frame_local_height v' X b w f (fun j => (Q j).1) := by
    intro v'
    rw [← (Equiv.subtypePiEquivPi (p := fun _ Q => frame_place_condition X b N Q)).iSup_comp]
    rfl
  refine ⟨fun T => ?fin, fun v => ?inf⟩
  case inf =>
    have eva_108 : (Matrix.of fun i j => local_bound_of_norm_estimates_holds.exists_uniform_residue_bound v X b w f i (Q₁ j)).det ≠ 0 := by
      rw [local_bound_of_norm_estimates_holds.matrix_approximation_identity]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hc j _)) h_le_2281
    obtain ⟨γ, h_loc_14981, h_loc_22332⟩ :=
      h_loc_21030 E {Q : Place_1 base_field K // frame_place_condition X b N Q} v r (local_bound_of_norm_estimates_holds.exists_uniform_residue_bound v X b w f) ⟨Q₁, eva_108⟩
    refine ⟨γ, fun v' hv' => ⟨?_, fun i => ?_⟩⟩
    · rw [hvol]
      simp only [local_bound_of_norm_estimates_holds.absolute_value_extension_bound_6 X b w f v v' hv' hb hx hfv]
      exact h_loc_14981
    · intro Q hQ
      by_cases hQb : Q.val X.x ∈ Set.range b
      · obtain ⟨l₀, hl₀⟩ := hQb
        have h0 : ⨅ l, v' (Q.val X.x - b l) = 0 := by
          have : Nonempty (Fin s) := ⟨l₀⟩
          refine le_antisymm ?_ (le_ciInf fun l => v'.nonneg _)
          refine (ciInf_le (Set.finite_range _).bddBelow l₀).trans ?_
          rw [hl₀, sub_self, map_zero]
        rw [h0, zero_pow hw.ne', mul_zero]
        exact zero_le_one
      · have has_independent_restrictions : ∀ j, Q.finrank_le_sum_local_contributions 0 (f j) := fun j =>
          (h_ne_zero_828 K X s b hB w (f j) (hf j) Q hQ.1 hQb).1
        rw [local_bound_of_norm_estimates_holds.place_val_linear_combination hC Q _ f has_independent_restrictions, local_bound_of_norm_estimates_holds.inf_distance_eq_restricted_valuation v X b v' hv' hb ⟨Q, hQ⟩ (hx ⟨Q, hQ⟩)]
        have e1 : ∑ j, γ i j * local_bound_of_norm_estimates_holds.exists_uniform_residue_bound v X b w f j ⟨Q, hQ⟩ =
            (∑ j, γ i j * local_bound_of_norm_estimates_holds.pre E (Q.val (f j))) *
              (local_bound_of_norm_estimates_holds.pre E (Q.val X.x) -
                local_bound_of_norm_estimates_holds.pre E (b (local_bound_of_norm_estimates_holds.mab_100 v X b ⟨Q, hQ⟩))) ^ w := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [local_bound_of_norm_estimates_holds.exists_uniform_residue_bound]
          ring
        have e2 : v' (∑ j, up (γ i j) * Q.val (f j)) =
            v (∑ j, γ i j * local_bound_of_norm_estimates_holds.pre E (Q.val (f j))) := by
          rw [← hv']
          congr 1
          simp only [up, map_sum, map_mul, local_bound_of_norm_estimates_holds.algebra_map_pre (hfv ⟨Q, hQ⟩ _)]
        rw [e2, ← map_pow, ← map_mul, ← e1]
        exact h_loc_22332 i ⟨Q, hQ⟩
  case fin =>
    have key : ∀ e : E, {v : FinitePlace E | e ≠ 0 ∧ v e ≠ 1}.Finite := by
      intro e
      by_cases he : e = 0
      · simp [he]
      · have hs : (Function.mulSupport fun v : FinitePlace E => v e).Finite :=
          FinitePlace.hasFiniteMulSupport he
        exact hs.subset fun v wed_100 => wed_100.2
    have h_loc_9509 : ((⋃ Q : Fin r → {Q : Place_1 base_field K // frame_place_condition X b N Q},
        {v : FinitePlace E | (Matrix.of fun i j => local_bound_of_norm_estimates_holds.pre E ((Q j).1.val (f i))).det ≠ 0 ∧
          v (Matrix.of fun i j => local_bound_of_norm_estimates_holds.pre E ((Q j).1.val (f i))).det ≠ 1}) ∪
        ⋃ (Q : {Q : Place_1 base_field K // frame_place_condition X b N Q}) (l : Fin s),
          {v : FinitePlace E | local_bound_of_norm_estimates_holds.pre E (Q.1.val X.x) - local_bound_of_norm_estimates_holds.pre E (b l) ≠ 0 ∧
            v (local_bound_of_norm_estimates_holds.pre E (Q.1.val X.x) - local_bound_of_norm_estimates_holds.pre E (b l)) ≠ 1}).Finite :=
      (Set.finite_iUnion fun Q => key _).union
        (Set.finite_iUnion fun Q => Set.finite_iUnion fun l => key _)
    refine h_loc_9509.subset fun v wed_100 => ?_
    by_contra hnot
    apply wed_100
    have h1 : ∀ Q : Fin r → {Q : Place_1 base_field K // frame_place_condition X b N Q},
        (Matrix.of fun i j => local_bound_of_norm_estimates_holds.pre E ((Q j).1.val (f i))).det ≠ 0 →
          v.1 (Matrix.of fun i j => local_bound_of_norm_estimates_holds.pre E ((Q j).1.val (f i))).det = 1 := fun Q h => by
      by_contra h'
      exact hnot (Or.inl (Set.mem_iUnion.mpr ⟨Q, h, h'⟩))
    have h2 : ∀ (Q : {Q : Place_1 base_field K // frame_place_condition X b N Q}) (l : Fin s),
        local_bound_of_norm_estimates_holds.pre E (Q.1.val X.x) - local_bound_of_norm_estimates_holds.pre E (b l) ≠ 0 →
          v.1 (local_bound_of_norm_estimates_holds.pre E (Q.1.val X.x) - local_bound_of_norm_estimates_holds.pre E (b l)) = 1 := fun Q l h => by
      by_contra h'
      exact hnot (Or.inr (Set.mem_iUnion₂.mpr ⟨Q, l, h, h'⟩))
    have hle : ∀ e : E, (e ≠ 0 → v.1 e = 1) → v.1 e ≤ 1 := fun e he => by
      by_cases h : e = 0
      · simp [h]
      · exact (he h).le
    rw [hvol]
    simp only [local_bound_of_norm_estimates_holds.absolute_value_extension_bound_6 X b w f v.1 (T.fin v) (T.exists_finite_homogeneous_equations v) hb hx hfv,
      local_bound_of_norm_estimates_holds.matrix_approximation_identity, map_mul, map_prod, map_pow]
    have : Nonempty (Fin r → {Q : Place_1 base_field K // frame_place_condition X b N Q}) := ⟨Q₁⟩
    apply le_antisymm
    · refine ciSup_le fun Q => ?_
      exact mul_le_one₀ (Finset.prod_le_one₀ (fun j _ => pow_nonneg (v.1.nonneg _) _)
        fun j _ => pow_le_one₀ (v.1.nonneg _) (hle _ (h2 _ _))) (v.1.nonneg _) (hle _ (h1 Q))
    · refine le_ciSup_of_le (Set.finite_range _).bddAbove Q₁ ?_
      rw [h1 Q₁ h_le_2281, Finset.prod_eq_one fun j _ => by rw [h2 _ _ (hc j _), one_pow], mul_one]

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
