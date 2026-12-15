import P.PeriodPairSmul_M49963
import P.SeparatingFormFamily_M76739

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace field_point_height_estimate

variable {L Ω K W σ : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
  [AddCommGroup W] [Module K W]

theorem repr_eq_zero_of_mem_span_lt {e : Basis σ K W} {T : Set σ} {z : W} (hz : z ∈ Submodule.span K (e '' T))
    {j : σ} (hj : j ∉ T) : e.repr z j = 0 := by
  by_contra h
  exact hj (e.mem_span_image.mp hz (Finsupp.mem_support_iff.mpr h))

theorem mem_span_of_repr_zero {e : Basis σ K W} {T : Set σ} {z : W} (h : ∀ j, j ∉ T → e.repr z j = 0) :
    z ∈ Submodule.span K (e '' T) :=
  e.mem_span_image.mpr fun j hj => by
    by_contra hT
    exact (Finsupp.mem_support_iff.mp hj) (h j hT)

variable [Fintype σ] [IsAlgClosed K]

theorem prime_specialization_of_uniformizer {o : valuation_index_type σ} {G : Finset W} {e : Basis σ K W} {M : σ → is_metric_interpolant K}
    (hC : ProjectiveKobayashiChain L Ω o G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    ∃ w : σ → W, (∀ i, w i ∈ pow_mul_mem_of_span_mul_le V 1 (G : Set W) ∧ (∀ j, index_precedes o i j → e.repr (w i) j = 0) ∧
      V.valuation (e.repr (w i) i) = hom_100 (M i) V) ∧ ∀ g ∈ pow_mul_mem_of_span_mul_le V 1 (G : Set W), ∃ c : σ → K,
        (∀ i, c i ∈ V) ∧ g = ∑ i, c i • w i := by
  choose u hu0 hu using fun i => exists_valuation_realizer (M i) V
  choose z hz h_loc_9730 using fun i => ((hC i).2 V hV (u i)).mpr (hu i).le
  have hzr : ∀ i j, ¬index_precedes o j i → e.repr (z i) j = 0 := fun i j hj => repr_eq_zero_of_mem_span_lt (hz i) hj
  have hwi : ∀ i, e.repr (u i • e i + z i) i = u i := fun i => by
    simp [hzr i i (index_precedes.index_precedes_irrefl o i)]
  have h_loc_4901 : ∀ i j, index_precedes o i j → e.repr (u i • e i + z i) j = 0 := fun i j hij => by
    have eva_108 : i ≠ j := fun h => index_precedes.index_precedes_irrefl o i (h ▸ hij)
    simp [eva_108, hzr i j fun h => index_precedes.index_precedes_irrefl o i (index_precedes.trans hij h)]
  refine ⟨fun i => u i • e i + z i, fun i => ⟨h_loc_9730 i, h_loc_4901 i, by rw [hwi, hu]⟩, ?_⟩
  let _ : LinearOrder σ := LinearOrder.lift' (fun i => o.toSyn (Finsupp.single i 1))
    fun a b h => Finsupp.single_left_injective one_ne_zero (o.toSyn.injective h)
  have hlt : ∀ i j : σ, i < j → index_precedes o i j := fun _ _ h => h
  let f := (Fintype.orderIsoFinOfCardEq σ rfl).symm
  suffices key : ∀ n : ℕ, ∀ g ∈ pow_mul_mem_of_span_mul_le V 1 (G : Set W), (∀ j, n ≤ (f j : ℕ) → e.repr g j = 0) →
      ∃ c : σ → K, (∀ i, c i ∈ V) ∧ g = ∑ i, c i • (u i • e i + z i) from
    fun g hg => key _ g hg fun j hj => absurd hj (not_le.mpr (f j).isLt)
  intro n
  induction n with
  | zero =>
    intro g _ h
    refine ⟨0, fun _ => V.zero_mem, ?_⟩
    have : g = 0 := e.repr.injective (by ext j; simp [h j (Nat.zero_le _)])
    simp [this]
  | succ n ih =>
    intro g hg h
    by_cases hk : ∃ k, (f k : ℕ) = n
    · obtain ⟨k, hk⟩ := hk
      have hgt : ∀ j, j ≠ k → n ≤ (f j : ℕ) → n + 1 ≤ (f j : ℕ) := fun j hjk hj =>
        lt_of_le_of_ne (hk ▸ hj) fun e' => hjk (f.injective (Fin.ext (e'.symm.trans hk.symm ▸ rfl)))
      have hf : ∀ j, j ≠ k → n ≤ (f j : ℕ) → e.repr g j = 0 := fun j hjk hj => h j (hgt j hjk hj)
      have hkj : ∀ j, j ≠ k → n ≤ (f j : ℕ) → index_precedes o k j := fun j hjk hj => by
        have := hgt j hjk hj
        exact hlt k j (f.lt_iff_lt.mp (by rw [Fin.lt_def]; omega))
      set c0 := e.repr g k with hc0
      have hA : g - c0 • e k ∈ Submodule.span K (e '' {j | index_precedes o j k}) := mem_span_of_repr_zero fun j hj => by
        by_cases hjk : j = k
        · rw [hjk]; simp [c0]
        · have hn : n ≤ (f j : ℕ) := by
            by_contra hlt'
            exact hj (hlt j k (f.lt_iff_lt.mp (by rw [Fin.lt_def]; omega)))
          simp [hf j hjk hn, Ne.symm hjk]
      have hle : V.valuation c0 ≤ hom_100 (M k) V :=
        ((hC k).2 V hV c0).mp ⟨_, hA, by simpa using hg⟩
      set d := c0 / u k with has_matrix_derivative_at_ratio
      have hd : V.valuation d ≤ 1 := by
        rw [has_matrix_derivative_at_ratio, map_div₀, hu k]; exact (div_le_one₀ (homogeneous_vanishing_bound_pos _ _)).mpr hle
      obtain ⟨c, hc, mem_bot_of_is_algebraic⟩ := ih (g - d • (u k • e k + z k))
        (sub_mem hg (smul_mem_series_bound d (by simpa using hd) (h_loc_9730 k))) fun j hj => by
          by_cases hjk : j = k
          · rw [hjk, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, hwi, smul_eq_mul,
              has_matrix_derivative_at_ratio, div_mul_cancel₀ _ (hu0 k), sub_self]
          · rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, h_loc_4901 k j (hkj j hjk hj),
              hf j hjk hj]
            simp
      refine ⟨fun i => c i + if i = k then d else 0, fun i => ?_, ?_⟩
      · show c i + (if i = k then d else 0) ∈ V
        split_ifs
        · exact add_mem (hc i) ((V.valuation_le_one_iff d).mp hd)
        · simpa using hc i
      · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        rw [← mem_bot_of_is_algebraic]
        abel
    · exact ih g hg fun j hj => h j (lt_of_le_of_ne hj fun e' => hk ⟨j, e'.symm⟩)

end field_point_height_estimate

theorem field_point_height_estimate : number_field_valuation_comparison_2 := by
  intro L Ω K _ _ _ _ _ t x _ hx W σ _ _ _ o G e M hC V hV
  have := hx.closed
  exact field_point_height_estimate.prime_specialization_of_uniformizer hC hV

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
