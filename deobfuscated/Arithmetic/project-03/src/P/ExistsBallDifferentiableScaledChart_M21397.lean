module
public import P.Points_M97251
public import P.IntegralValuationPresentation_M84034

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

variable (F K Φ) in
structure LocalFrameFamily where
  frame : Φ → Frame F K
  number_field_extension_identity : HeightOneSpectrum (𝓞 F) → Set Φ
  dedekind_extension_identity : InfinitePlace F → Set Φ
  fibers_nonempty : ∀ l, (number_field_extension_identity l).Nonempty
  fiber_nonempty_1 : ∀ v, (dedekind_extension_identity v).Nonempty

def Frame.frame_monomial_coefficient (η : Frame F K) (k : ℕ) {m : ℕ} (g : Fin m → K) (γ : Fin m → ℕ) (i : ℕ) (s : K) : F :=
  (η.polynomial_of_adjoin_element (η.triv k s * ∏ a, η.triv k (g a) ^ γ a)).coeff i

namespace LocalFrameFamily

variable (S : LocalFrameFamily F K Φ)

def exists_ball_differentiable_scaled_chart (E : Submodule F K) (k : ℕ) (l : HeightOneSpectrum (𝓞 F)) : Submodule (𝓞 F) K where
  carrier := {s | s ∈ E ∧ ∀ c ∈ S.number_field_extension_identity l, (S.frame c).triv k s ∈ (S.frame c).finite_place_subring l}
  zero_mem' := ⟨zero_mem _, fun c _ => by rw [map_zero]; exact zero_mem _⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun c hc => by rw [map_add]; exact add_mem (h.2 c hc) (h'.2 c hc)⟩
  smul_mem' a s h := by
    rw [← algebraMap_smul F a s]
    exact ⟨E.smul_mem _ h.1, fun c hc => by
      rw [map_smul]; exact Frame.smul_mem_finite_place_subring (l.valuation_le_one a) (h.2 c hc)⟩

def dis_101 (E : Submodule F K) (k : ℕ) : Submodule (𝓞 F) K := ⨅ l, S.exists_ball_differentiable_scaled_chart E k l

def norm (B k : ℕ) (v : InfinitePlace F) (s : K) : ℝ :=
  ⨆ c : S.dedekind_extension_identity v, (S.frame c).valued_linear_size v B ((S.frame c).triv k s)

structure BoundedSectionFrames (E : Submodule F K) (k n D : ℕ) : Prop where
  degree_le : ∀ c, (S.frame c).residue_degree_eq_finrank_of_surjective ≤ n
  isBounded : ∀ c, ∀ s ∈ E, (S.frame c).local_value_condition D ((S.frame c).triv k s)

variable {S} {E E' E'' : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F} {B k j : ℕ} {s t : K}

theorem mem_place_ideal_iff : s ∈ S.exists_ball_differentiable_scaled_chart E k l ↔
    s ∈ E ∧ ∀ c ∈ S.number_field_extension_identity l, (S.frame c).triv k s ∈ (S.frame c).finite_place_subring l := Iff.rfl

theorem discrete_iff_forall_chart : s ∈ S.dis_101 E k ↔ ∀ l, s ∈ S.exists_ball_differentiable_scaled_chart E k l := Submodule.mem_iInf _

private theorem height_one_spectrum_nonempty : Nonempty (HeightOneSpectrum (𝓞 F)) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 F)
  exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField F)⟩⟩

theorem mem_of_mem_discrete_subset (h : s ∈ S.dis_101 E k) : s ∈ E := by
  obtain ⟨l⟩ := height_one_spectrum_nonempty (F := F)
  exact (discrete_iff_forall_chart.1 h l).1

theorem smul_mem_scaled_chart {c : F} (hc : l.valuation F c ≤ 1) (h : s ∈ S.exists_ball_differentiable_scaled_chart E k l) : c • s ∈ S.exists_ball_differentiable_scaled_chart E k l :=
  ⟨E.smul_mem c h.1, fun c' hc' => by rw [map_smul]; exact Frame.smul_mem_finite_place_subring hc (h.2 c' hc')⟩

theorem scaled_chart_mul (h : s ∈ S.exists_ball_differentiable_scaled_chart E k l) (h' : t ∈ S.exists_ball_differentiable_scaled_chart E' j l) (hE : s * t ∈ E'') :
    s * t ∈ S.exists_ball_differentiable_scaled_chart E'' (k + j) l :=
  ⟨hE, fun c hc => by rw [Frame.triv_add_mul]; exact mul_mem (h.2 c hc) (h'.2 c hc)⟩

omit [NumberField F] in
private theorem triv_prod (η : Frame F K) (k : ℕ) {m : ℕ} (u : Fin m → K) :
    η.triv (k * m) (∏ i, u i) = ∏ i, η.triv k (u i) := by
  simp [Finset.prod_mul_distrib, pow_mul]

theorem prod_mem_integer_coordinates {m : ℕ} {u : Fin m → K} (h : ∀ i, u i ∈ S.dis_101 E k) (hE : ∏ i, u i ∈ E') :
    ∏ i, u i ∈ S.dis_101 E' (k * m) := by
  refine discrete_iff_forall_chart.2 fun l => ⟨hE, fun c hc => ?_⟩
  rw [triv_prod]
  exact Subring.prod_mem _ fun i _ => (discrete_iff_forall_chart.1 (h i) l).2 c hc

theorem mem_chart_iff_triv_mem {c : Φ} (hc : S.number_field_extension_identity l = {c}) {W : ValuationSubring K} {y : K} {G : F[X][Y]}
    (hW : (S.frame c).IntegralValuationPresentation l W y G) {n D : ℕ} (hE : S.BoundedSectionFrames E k n D) :
    s ∈ S.exists_ball_differentiable_scaled_chart E k l ↔ s ∈ E ∧ (S.frame c).triv k s ∈ W := by
  rw [mem_place_ideal_iff, hc]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact and_congr_right fun hs => ⟨hW.finite_place_subring_subset_valuation, hW.mem_finite_place_subring_iff (hE.isBounded c s hs).1⟩

variable [Finite Φ]

omit [NumberField F] in
theorem frame_size_le_norm {c : Φ} (hc : c ∈ S.dedekind_extension_identity v) (s : K) :
    (S.frame c).valued_linear_size v B ((S.frame c).triv k s) ≤ S.norm B k v s :=
  le_ciSup (f := fun c : S.dedekind_extension_identity v => (S.frame c).valued_linear_size v B ((S.frame c).triv k s))
    (Finite.bddAbove_range _) ⟨c, hc⟩

omit [NumberField F] in
theorem exists_frame_realizing_norm (s : K) :
    ∃ c ∈ S.dedekind_extension_identity v, S.norm B k v s = (S.frame c).valued_linear_size v B ((S.frame c).triv k s) := by
  have := (S.fiber_nonempty_1 v).to_subtype
  obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite
    (f := fun c : S.dedekind_extension_identity v => (S.frame c).valued_linear_size v B ((S.frame c).triv k s))
  exact ⟨c.1, c.2, hc.symm⟩

theorem place_norm_nonneg (s : K) : 0 ≤ S.norm B k v s := by
  obtain ⟨c, -, h⟩ := S.exists_frame_realizing_norm (B := B) (k := k) (v := v) s
  rw [h]
  exact Frame.valued_linear_size_nonneg _

theorem place_norm_add_le (s t : K) : S.norm B k v (s + t) ≤ S.norm B k v s + S.norm B k v t := by
  obtain ⟨c, hc, h⟩ := S.exists_frame_realizing_norm (B := B) (k := k) (v := v) (s + t)
  rw [h, map_add]
  exact (Frame.frame_size_add_le _ _).trans (add_le_add (frame_size_le_norm hc s) (frame_size_le_norm hc t))

omit [NumberField F] [Finite Φ] in
theorem valuation_smul_of_correspondence (c : F) (s : K) : S.norm B k v (c • s) = v c * S.norm B k v s := by
  simp only [norm, map_smul, Frame.valued_linear_size_smul]
  exact (Real.mul_iSup_of_nonneg (by positivity) _).symm

theorem graded_norm_mul_le (s t : K) : S.norm B (k + j) v (s * t) ≤ S.norm B k v s * S.norm B j v t := by
  obtain ⟨c, hc, h⟩ := S.exists_frame_realizing_norm (B := B) (k := k + j) (v := v) (s * t)
  rw [h, Frame.triv_add_mul]
  exact (Frame.valued_linear_size_mul_le _ _).trans
    (mul_le_mul (frame_size_le_norm hc s) (frame_size_le_norm hc t) (Frame.valued_linear_size_nonneg _) (place_norm_nonneg s))

theorem norm_prod_three_le {m : ℕ} (u : Fin m → K) : S.norm B (k * m) v (∏ i, u i) ≤ ∏ i, S.norm B k v (u i) := by
  induction m with
  | zero =>
    simp only [mul_zero, Fin.prod_univ_zero]
    obtain ⟨c, -, h⟩ := S.exists_frame_realizing_norm (B := B) (k := 0) (v := v) 1
    have h1 := Frame.valued_linear_size_pow (η := S.frame c) (v := v) (B := B) 1 0
    simp only [pow_zero] at h1
    simp [h, h1]
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, show k * (m + 1) = k + k * m by ring]
    exact (graded_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ih _) (place_norm_nonneg _))

end LocalFrameFamily

end w_arith.scalar_extension_condition_1
