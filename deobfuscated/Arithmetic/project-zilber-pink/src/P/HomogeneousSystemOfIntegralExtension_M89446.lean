module

public import P.PolynomialAtlasHypotheses_M31764

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

variable {B : Type} [Fintype B]

theorem measurable_set_equivariant_domain (τ : B → ℝ) (c N : ℝ) : MeasurableSet (EquivariantDomainMap τ c N) := by
  unfold EquivariantDomainMap; measurability

theorem domain_coordinates_bounded (τ : B → ℝ) (c N : ℝ) : ∀ x ∈ EquivariantDomainMap τ c N, ∀ β, 0 ≤ x β ∧ x β ≤ N := by
  rintro x ⟨h0, hs, -⟩ β
  exact ⟨h0 β, (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ β)).trans hs.le⟩

theorem volume_equivariant_domain_ne_top (τ : B → ℝ) (c N : ℝ) : volume (EquivariantDomainMap τ c N) ≠ ⊤ :=
  ((measure_mono fun x hx => (⟨fun β => (domain_coordinates_bounded τ c N x hx β).1,
    fun β => (domain_coordinates_bounded τ c N x hx β).2⟩ : x ∈ Set.Icc 0 fun _ => N)).trans_lt
    isCompact_Icc.measure_lt_top).ne

theorem domain_volume_monotone {τ : B → ℝ} {c c' N N' : ℝ} (hc : c ≤ c') (hN : N ≤ N') :
    volume.real (EquivariantDomainMap τ c N) ≤ volume.real (EquivariantDomainMap τ c' N') :=
  measureReal_mono (fun _ ⟨h0, hs, hτ⟩ => ⟨h0, hs.trans_le hN, hτ.trans hc⟩) (volume_equivariant_domain_ne_top _ _ _)

theorem le_volume_bounded_vectors {N : ℝ} (hN : 0 < N) :
    (N / Fintype.card B) ^ Fintype.card B ≤ volume.real (bounded_real_vectors B N) := by
  rcases isEmpty_or_nonempty B with hB | hB
  · have e : bounded_real_vectors B N = Set.univ := by ext x; simp [bounded_real_vectors, EquivariantDomainMap, hN]
    rw [e, ← Set.pi_univ (Set.univ : Set   B), measureReal_def, volume_pi_pi]; simp
  have hb : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hsub : (Set.univ.pi fun _ : B => Set.Ico (0 : ℝ) (N / Fintype.card B)) ⊆ bounded_real_vectors B N := by
    intro x hx
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ico, true_implies] at hx
    refine ⟨fun β => (hx β).1, ?_, by simp⟩
    calc ∑ β, x β < ∑ _β : B, N / Fintype.card B :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun β _ => (hx β).2
      _ = N := by simp; field_simp
  calc (N / Fintype.card B) ^ Fintype.card B
      = volume.real (Set.univ.pi fun _ : B => Set.Ico (0 : ℝ) (N / Fintype.card B)) := by
        rw [measureReal_def, Real.volume_pi_Ico_toReal fun _ => by positivity]; simp [div_pow]
    _ ≤ _ := measureReal_mono hsub (volume_equivariant_domain_ne_top 0 0 N)

theorem volume_bounded_real_vectors_pos {N : ℝ} (hN : 0 < N) : 0 < volume.real (bounded_real_vectors B N) := by
  refine lt_of_lt_of_le ?_ (le_volume_bounded_vectors hN)
  rcases (Fintype.card B).eq_zero_or_pos with h | h
  · simp [h]
  · exact pow_pos (div_pos hN (by exact_mod_cast h)) _

private theorem domain_volume_le_add_error {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) :
    volume.real (EquivariantDomainMap τ c' N') ≤ volume.real (EquivariantDomainMap τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  set S := (fun x : B → ℝ => x + (Pi.single β (-t) : B → ℝ)) ⁻¹' EquivariantDomainMap τ c N
  set I := Set.Icc (0 : B → ℝ) (Function.update (fun _ => N') β t)
  have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := fun γ => by
    rcases eq_or_ne γ β with rfl | h <;> simp [*]
  have hS : volume S = volume (EquivariantDomainMap τ c N) := measure_preimage_add_right _ _ _
  have hI : volume.real I = t * N' ^ (Fintype.card B - 1) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem, Finset.card_univ_diff]
  have hsub : EquivariantDomainMap τ c' N' ⊆ S ∪ I := by
    intro x hx
    obtain ⟨h0, hs, h_mem_2368⟩ := id hx
    by_cases hxt : x β ≤ t
    · refine Or.inr ⟨h0, fun γ => ?_⟩
      rcases eq_or_ne γ β with rfl | h
      · simpa using hxt
      · simpa [h] using (domain_coordinates_bounded τ c' N' x hx γ).2
    · push_neg at hxt
      refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · rcases eq_or_ne γ β with rfl | h
        · simp; linarith
        · simpa [h] using h0 γ
      · simp [Finset.sum_add_distrib]; linarith
      · simp [Finset.sum_add_distrib, mul_add, Pi.single_apply]; linarith
  calc volume.real (EquivariantDomainMap τ c' N') ≤ volume.real (S ∪ I) :=
        measureReal_mono hsub (measure_union_ne_top (hS ▸ volume_equivariant_domain_ne_top _ _ _)
          (isCompact_Icc.measure_lt_top.ne))
    _ ≤ volume.real S + volume.real I := measureReal_union_le _ _
    _ = _ := by rw [hI, measureReal_def, hS, ← measureReal_def]

private theorem boundary_le_scaled_volume [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤
      (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (bounded_real_vectors B N) := by
  have h1 := le_volume_bounded_vectors (B := B) hN
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  rw [hb] at h1 ⊢
  push_cast at h1 ⊢
  calc 2 * s * (N + s) ^ b ≤ 2 * s * (2 * N) ^ b := by gcongr; linarith
    _ = 2 * ((b + 1) * (N / (b + 1))) * (s / N) * (2 * ((b + 1) * (N / (b + 1)))) ^ b := by
        rw [mul_div_cancel₀ _ (by positivity), mul_assoc 2 N, mul_div_cancel₀ _ hN.ne']
    _ = (2 * (b + 1)) ^ (b + 1) * (s / N) * (N / (b + 1)) ^ (b + 1) := by
        generalize ((b : ℝ) + 1) = q; ring
    _ ≤ _ := by gcongr

theorem exists_bounded_vector_volume_estimate (B : Type) [Fintype B] : ∃ C : ℝ, 0 ≤ C ∧ ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (bounded_real_vectors B (N + s)) ≤ (1 + C * (s / N)) * volume.real (bounded_real_vectors B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (EquivariantDomainMap τ (c + s) (N + s)) ≤
        volume.real (EquivariantDomainMap τ c N) + C * (s / N) * volume.real (bounded_real_vectors B N) := by
  rcases isEmpty_or_nonempty B with hB | hB
  · refine ⟨1, zero_le_one, fun N s hN hs _ => ⟨?_, fun _ _ _ ⟨β, _⟩ => isEmptyElim β⟩⟩
    have e : bounded_real_vectors B (N + s) = bounded_real_vectors B N := by
      ext x; simp [bounded_real_vectors, EquivariantDomainMap, hN, add_pos_of_pos_of_nonneg hN hs]
    rw [e]
    exact le_mul_of_one_le_left measureReal_nonneg (by simp; positivity)
  refine ⟨(2 * Fintype.card B) ^ Fintype.card B, by positivity, fun N s hN hs hsN => ⟨?_, ?_⟩⟩
  · have h := domain_volume_le_add_error (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s)
      (Classical.arbitrary B) (by linarith) (by linarith) (by simp) (by linarith)
    have := boundary_le_scaled_volume (B := B) hN hs hsN
    simp only [bounded_real_vectors] at this ⊢
    nlinarith
  · rintro τ c hτ ⟨β, hβ⟩
    have h := domain_volume_le_add_error (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by linarith) (by linarith) (by nlinarith) (by linarith)
    linarith [boundary_le_scaled_volume (B := B) hN hs hsN]

private theorem bounded_multiindices_finite_and_card_le {σ : Type} [Fintype σ] (n : ℕ) : {a : σ →₀ ℕ | ∀ v, a v ≤ n}.Finite ∧
    {a : σ →₀ ℕ | ∀ v, a v ≤ n}.ncard ≤ (n + 1) ^ Fintype.card σ := by
  classical
  have hm : Set.MapsTo (fun a : σ →₀ ℕ => ⇑a) {a | ∀ v, a v ≤ n}
      (Fintype.piFinset fun _ : σ => Finset.range (n + 1) : Set (σ → ℕ)) := fun a ha => by
    simpa [Nat.lt_succ_iff] using ha
  have hi : Set.InjOn (fun a : σ →₀ ℕ => ⇑a) {a | ∀ v, a v ≤ n} := DFunLike.coe_injective.injOn
  exact ⟨Set.Finite.of_injOn hm hi (Finset.finite_toSet _),
    (Set.ncard_le_ncard_of_injOn _ hm hi).trans (by rw [Set.ncard_coe_finset]; simp)⟩

def homogeneous_system_of_integral_extension (w τ : B → ℝ) (c N : ℝ) : Set (B →₀ ℕ) := {a | (fun β => a β / w β) ∈ EquivariantDomainMap τ c N}

theorem affine_open_field_points {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (τ : B → ℝ) (c N : ℝ) :
    (homogeneous_system_of_integral_extension w τ c N).Finite := by
  obtain ⟨n, hn⟩ := Finite.exists_le fun β => ⌈N * w β⌉₊
  refine (bounded_multiindices_finite_and_card_le (σ := B) n).1.subset fun a ha β => ?_
  have h : (a β : ℝ) / w β ≤ N := (domain_coordinates_bounded τ c N _ ha β).2
  rw [div_le_iff₀ (by linarith [hw β])] at h
  have : (a β : ℝ) ≤ n := h.trans ((Nat.le_ceil _).trans (by exact_mod_cast hn β))
  exact_mod_cast this

private def box (w : B → ℝ) (a : B →₀ ℕ) : Set (B → ℝ) :=
  Set.univ.pi fun β => Set.Ico (a β / w β) ((a β + 1) / w β)

omit [Fintype B] in
private theorem mem_box_of_weight_gap {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) {a : B →₀ ℕ} {x : B → ℝ} :
    x ∈ box w a ↔ ∀ β, (a β : ℝ) ≤ x β * w β ∧ x β * w β < a β + 1 := by
  simp only [box, Set.mem_pi, Set.mem_univ, Set.mem_Ico, true_implies]
  exact forall_congr' fun β => by
    rw [div_le_iff₀ (by linarith [hw β]), lt_div_iff₀ (by linarith [hw β])]

private theorem weight_prod_mul_box_volume_eq_one {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (a : B →₀ ℕ) :
    (∏ β, w β) * volume.real (box w a) = 1 := by
  have hw0 : ∀ β, 0 < w β := fun β => by linarith [hw β]
  rw [measureReal_def, box, Real.volume_pi_Ico_toReal fun β =>
    div_le_div_of_nonneg_right (by linarith) (hw0 β).le, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun β _ => by have := hw0 β; field_simp; ring

private theorem volume_box_ne_top (w : B → ℝ) (a : B →₀ ℕ) : volume (box w a) ≠ ⊤ := by
  rw [box, Real.volume_pi_Ico]; exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

private theorem weighted_volume_union_boxes {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (S : Finset (B →₀ ℕ)) :
    (∏ β, w β) * volume.real (⋃ a ∈ S, box w a) = S.card := by
  have hd : (S : Set (B →₀ ℕ)).PairwiseDisjoint (box w) := by
    intro a _ a' _ eva_108
    refine Set.disjoint_left.2 fun x hx hx' => eva_108 (Finsupp.ext fun β => ?_)
    obtain ⟨h1, h2⟩ := (mem_box_of_weight_gap hw).1 hx β
    obtain ⟨h3, h4⟩ := (mem_box_of_weight_gap hw).1 hx' β
    have : a β < a' β + 1 := by exact_mod_cast h1.trans_lt h4
    have : a' β < a β + 1 := by exact_mod_cast h3.trans_lt h2
    omega
  rw [measureReal_biUnion_finset hd (fun a _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    (fun a _ => volume_box_ne_top w a),
    Finset.mul_sum]
  simp [weight_prod_mul_box_volume_eq_one hw]

theorem volume_le_card {w τ : B → ℝ} (hw : ∀ β, 1 ≤ w β) (hτ : ∀ β, 0 ≤ τ β) (c N : ℝ) :
    (∏ β, w β) * volume.real (EquivariantDomainMap τ c N) ≤ (homogeneous_system_of_integral_extension w τ c N).ncard := by
  have hf := affine_open_field_points hw τ c N
  have hw0 : ∀ β, 0 < w β := fun β => by linarith [hw β]
  rw [Set.ncard_eq_toFinset_card _ hf, ← weighted_volume_union_boxes hw]
  refine mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx => ?_)
    (measure_biUnion_lt_top hf.toFinset.finite_toSet fun a _ => (volume_box_ne_top w a).lt_top).ne)
    (Finset.prod_nonneg fun β _ => (hw0 β).le)
  obtain ⟨h0, hs, h_mem_2368⟩ := hx
  set a : B →₀ ℕ := Finsupp.equivFunOnFinite.symm fun β => ⌊x β * w β⌋₊
  have hab : ∀ β, (a β : ℝ) / w β ≤ x β := fun β => by
    rw [div_le_iff₀ (hw0 β)]; exact Nat.floor_le (mul_nonneg (h0 β) (hw0 β).le)
  simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
  refine ⟨a, ⟨fun β => div_nonneg (Nat.cast_nonneg _) (hw0 β).le,
    (Finset.sum_le_sum fun β _ => hab β).trans_lt hs,
    (Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hab β) (hτ β)).trans h_mem_2368⟩,
    (mem_box_of_weight_gap hw).2 fun β => ⟨Nat.floor_le (mul_nonneg (h0 β) (hw0 β).le),
      Nat.lt_floor_add_one _⟩⟩

theorem weighted_volume_bound {w τ : B → ℝ} (hw : ∀ β, 1 ≤ w β) (hτ : ∀ β, 0 ≤ τ β ∧ τ β ≤ 1) (c N : ℝ) :
    ((homogeneous_system_of_integral_extension w τ c N).ncard : ℝ) ≤
      (∏ β, w β) * volume.real (EquivariantDomainMap τ (c + Fintype.card B) (N + Fintype.card B)) := by
  have hf := affine_open_field_points hw τ c N
  have hw0 : ∀ β, 0 < w β := fun β => by linarith [hw β]
  rw [Set.ncard_eq_toFinset_card _ hf, ← weighted_volume_union_boxes hw]
  refine mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx => ?_) (volume_equivariant_domain_ne_top _ _ _))
    (Finset.prod_nonneg fun β _ => (hw0 β).le)
  simp only [Set.mem_iUnion, Set.Finite.mem_toFinset] at hx
  obtain ⟨a, ⟨-, hs, h_mem_2368⟩, hxa⟩ := hx
  have hb : ∀ β, 0 ≤ x β ∧ x β ≤ a β / w β + 1 := fun β => by
    obtain ⟨h1, h2⟩ := (mem_box_of_weight_gap hw).1 hxa β
    refine ⟨by nlinarith [hw0 β, (Nat.cast_nonneg (a β) : (0 : ℝ) ≤ a β)], ?_⟩
    rw [div_add_one (hw0 β).ne', le_div_iff₀ (hw0 β)]; linarith [hw β]
  refine ⟨fun β => (hb β).1, ?_, ?_⟩
  · calc ∑ β, x β ≤ ∑ β, ((a β : ℝ) / w β + 1) := Finset.sum_le_sum fun β _ => (hb β).2
      _ < N + Fintype.card B := by rw [Finset.sum_add_distrib]; simp; linarith
  · calc ∑ β, τ β * x β ≤ ∑ β, (τ β * (a β / w β) + 1) := Finset.sum_le_sum fun β _ => by
          nlinarith [mul_le_mul_of_nonneg_left (hb β).2 (hτ β).1, (hτ β).2]
      _ ≤ c + Fintype.card B := by rw [Finset.sum_add_distrib]; simp; linarith

private theorem exists_small_growth_step {f : ℕ → ℝ} {M k : ℕ} {η : ℝ} (hη : 0 < η) (h₀ : 1 ≤ f 0)
    (hf : ∀ i, f i ≤ (i * M + 1) ^ k) : ∃ i, f (i + 1) ≤ (1 + η) * f i := by
  by_contra! h
  have hg : ∀ i, (1 + η) ^ i ≤ f i := fun i => by
    induction i with
    | zero => simpa using h₀
    | succ i ih =>
      rw [pow_succ]; nlinarith [h i, mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 + η)]
  have hC : (0 : ℝ) < ((M : ℝ) + 1) ^ k := by positivity
  obtain ⟨i, hi, hi1⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt k
    (by linarith : (1 : ℝ) < 1 + η)).eventually (gt_mem_nhds (inv_pos.2 hC))).and
    (eventually_ge_atTop 1)).exists
  have h1 : ((i : ℝ) * M + 1) ^ k ≤ ((M + 1) * i) ^ k := by
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    gcongr; nlinarith
  rw [div_lt_iff₀ (by positivity), lt_inv_mul_iff₀ hC] at hi
  linarith [((hg i).trans (hf i)).trans (h1.trans_eq (mul_pow _ _ _))]

omit [Fintype B] in
private theorem residue_depth_set_bound [DecidableEq B] {p : ℕ} (hp : 0 < p) {dep s : B → ℕ} {n : ℕ}
    (hn : ∀ β, s β ≤ n) :
    {I : PolynomialElimination_2.Mat_100 dep | ∀ β, PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β ≤ s β} ⊆ {I | ∀ v, I v ≤ n} :=
  fun I hI v => (Finsupp.le_weight (fun u : PolynomialElimination_2.RelationTerm dep =>
    if u.1.1 = v.1.1 then p ^ u.1.2 else 0) (by simp [hp.ne']) I).trans ((hI v.1.1).trans (hn _))

theorem finite_bounded_valuation_indices [DecidableEq B] (p : ℕ) (hp : 0 < p) (j s : B → ℕ) :
    {I : PolynomialElimination_2.Mat_100 (relation_term_degree j) | ∀ β, PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β ≤ s β}.Finite := by
  obtain ⟨n, hn⟩ := Finite.exists_le s
  exact (bounded_multiindices_finite_and_card_le n).1.subset (residue_depth_set_bound hp hn)

theorem exists_adjoint_span_weights [DecidableEq B] (p : ℕ) (hp : 0 < p) (j c : B → ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : B → ℕ,
    ({I : PolynomialElimination_2.Mat_100 (relation_term_degree j) | ∀ β, PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β ≤ s β + c β}.ncard : ℝ) ≤
      (1 + η) * {I : PolynomialElimination_2.Mat_100 (relation_term_degree j) | ∀ β, PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β ≤ s β}.ncard := by
  obtain ⟨M, hM⟩ := Finite.exists_le c
  have hc : ∀ i : ℕ, {I : PolynomialElimination_2.Mat_100 (relation_term_degree j) | ∀ β, PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β ≤ i * c β}
      ⊆ {I | ∀ v, I v ≤ i * M} := fun i => residue_depth_set_bound hp fun β => Nat.mul_le_mul_left i (hM β)
  obtain ⟨i, hi⟩ := exists_small_growth_step (M := M)
    (f := fun i => ({I : PolynomialElimination_2.Mat_100 (relation_term_degree j) | ∀ β,
      PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β ≤ i * c β}.ncard : ℝ)) hη (by
      have := (Set.ncard_pos ((bounded_multiindices_finite_and_card_le _).1.subset (hc 0))).2
        ⟨0, fun β => by simp [PolynomialElimination_2.exists_ring_maps_with_nilpotent_images]⟩
      exact_mod_cast this) fun i => by
    have := (Set.ncard_le_ncard (hc i) (bounded_multiindices_finite_and_card_le _).1).trans (bounded_multiindices_finite_and_card_le (i * M)).2
    exact_mod_cast this
  exact ⟨fun β => i * c β, by simpa [add_mul] using hi⟩

end Ari_102.Pri_101.prime_power_bound_condition
