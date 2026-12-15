module
public import P.NumberFieldCoordinateCondition_M82179

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

variable {ι : Type*}

private def block_graph (p : ι → ℕ) (𝓑 : Finset (Finset ι)) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j => p i = p j ∧ ∃ I ∈ 𝓑, i ∈ I ∧ j ∈ I

private def index_family_condition (p : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : Prop :=
  ∃ j, (block_graph p 𝓑).Reachable i j ∧ ∃ I ∈ 𝓑, j ∈ I ∧ ∃ k ∈ I, p k ≠ p j

private def subset_family_condition (p : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : Prop :=
  p i ≠ 1 ∧ ¬index_family_condition p 𝓑 i

private def weighted_incidence_count (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : ℕ :=
  sInf (e '' {j | (block_graph p 𝓑).Reachable i j})

open Classical in
private def block_vertex_weight (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (m₀ P : ℕ) (i : ι) : ℕ :=
  if subset_family_condition p 𝓑 i then P * ((weighted_incidence_count p e 𝓑 i - m₀) / P) else 0

variable {p e : ι → ℕ} {𝓑 : Finset (Finset ι)}

private theorem adj_implies_equal_label_and_common_block {i j : ι} (h : (block_graph p 𝓑).Adj i j) :
    p i = p j ∧ i ≠ j ∧ ∃ I ∈ 𝓑, i ∈ I ∧ j ∈ I := by
  rcases (SimpleGraph.fromRel_adj _ _ _).1 h with
    ⟨eva_108, ⟨hp, I, hI, hi, hj⟩ | ⟨hp, I, hI, hj, hi⟩⟩
  · exact ⟨hp, eva_108, I, hI, hi, hj⟩
  · exact ⟨hp.symm, eva_108, I, hI, hi, hj⟩

private theorem label_eq_of_reachable {i j : ι} (h : (block_graph p 𝓑).Reachable i j) :
    p i = p j := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (adj_implies_equal_label_and_common_block hadj).1.trans ih

private theorem reachable_of_same_label {I : Finset ι} (hI : I ∈ 𝓑) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hp : p i = p j) : (block_graph p 𝓑).Reachable i j := by
  by_cases hij : i = j
  · exact hij ▸ SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
      ⟨hij, Or.inl ⟨hp, I, hI, hi, hj⟩⟩)

private theorem exponent_le_of_walk {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {u v : ι} (w : (block_graph p 𝓑).Walk u v) : p u ≠ 1 → e u ≤ e v + w.length * B := by
  induction w with
  | nil => intro _; simp
  | cons hadj w ih =>
    intro hp
    obtain ⟨hpe, eva_108, I, hI, ha, hb⟩ := adj_implies_equal_label_and_common_block hadj
    have h1 := (hB I hI _ ha _ hb eva_108 hp).2 hpe
    have h2 := ih fun h => hp (hpe.trans h)
    rw [SimpleGraph.Walk.length_cons, add_mul, one_mul]
    omega

private theorem exponent_le_of_reachable [Fintype ι] {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {u v : ι} (h : (block_graph p 𝓑).Reachable u v) (hp : p u ≠ 1) :
    e u ≤ e v + (Fintype.card ι - 1) * B := by
  obtain ⟨w, hw⟩ := h.exists_isPath
  have hlen := hw.length_lt
  calc e u ≤ e v + w.length * B := exponent_le_of_walk hB w hp
    _ ≤ e v + (Fintype.card ι - 1) * B := by
      gcongr
      omega

private theorem exponent_lt_card_mul [Fintype ι] {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {i : ι} (hp : p i ≠ 1) (ha : index_family_condition p 𝓑 i) : e i < Fintype.card ι * B := by
  obtain ⟨j, hij, I, hI, hj, k, hk, hpk⟩ := ha
  have hpj : p j ≠ 1 := (label_eq_of_reachable hij) ▸ hp
  have hjk : j ≠ k := fun h => hpk (h ▸ rfl)
  have h1 := (hB I hI j hj k hk hjk hpj).1 (Ne.symm hpk)
  have h2 := exponent_le_of_reachable hB hij hp
  have hc : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have h3 := Nat.succ_mul (Fintype.card ι - 1) B
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hc] at h3
  omega

private theorem component_data_eq_of_reachable {i j : ι} (h : (block_graph p 𝓑).Reachable i j) :
    weighted_incidence_count p e 𝓑 i = weighted_incidence_count p e 𝓑 j ∧ (index_family_condition p 𝓑 i ↔ index_family_condition p 𝓑 j) := by
  refine ⟨?_, ⟨fun ⟨x, hx, hr⟩ => ⟨x, h.symm.trans hx, hr⟩,
    fun ⟨x, hx, hr⟩ => ⟨x, h.trans hx, hr⟩⟩⟩
  have hs : {x | (block_graph p 𝓑).Reachable i x} = {x | (block_graph p 𝓑).Reachable j x} :=
    Set.ext fun x => ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩
  simp only [weighted_incidence_count, hs]

private theorem normalized_exponent_eq_of_reachable {m₀ P : ℕ} {i j : ι} (h : (block_graph p 𝓑).Reachable i j) :
    block_vertex_weight p e 𝓑 m₀ P i = block_vertex_weight p e 𝓑 m₀ P j := by
  obtain ⟨stable_subspace_of_commuting_span, h_arg_11103⟩ := component_data_eq_of_reachable (e := e) h
  have hl : subset_family_condition p 𝓑 i ↔ subset_family_condition p 𝓑 j := by
    rw [subset_family_condition, subset_family_condition, label_eq_of_reachable h, h_arg_11103]
  by_cases hi : subset_family_condition p 𝓑 i
  · simp only [block_vertex_weight, hi, hl.1 hi, ↓reduceIte, stable_subspace_of_commuting_span]
  · simp only [block_vertex_weight, hi, mt hl.2 hi, ↓reduceIte]

private theorem reachable_minimum_spec (i : ι) :
    (∃ j, (block_graph p 𝓑).Reachable i j ∧ e j = weighted_incidence_count p e 𝓑 i) ∧
      ∀ j, (block_graph p 𝓑).Reachable i j → weighted_incidence_count p e 𝓑 i ≤ e j := by
  refine ⟨?_, fun j hj => Nat.sInf_le ⟨j, hj, rfl⟩⟩
  obtain ⟨j, hj, h_le_7686⟩ := Nat.sInf_mem (s := e '' {j | (block_graph p 𝓑).Reachable i j})
    ⟨e i, i, SimpleGraph.Reachable.refl _, rfl⟩
  exact ⟨j, hj, h_le_7686⟩

private theorem periodic_offset_spec {m₀ P : ℕ} (hP : 0 < P) (i : ι) :
    P ∣ block_vertex_weight p e 𝓑 m₀ P i ∧ block_vertex_weight p e 𝓑 m₀ P i ≤ weighted_incidence_count p e 𝓑 i - m₀ ∧
      (subset_family_condition p 𝓑 i → weighted_incidence_count p e 𝓑 i - m₀ < block_vertex_weight p e 𝓑 m₀ P i + P) ∧
      (¬subset_family_condition p 𝓑 i → block_vertex_weight p e 𝓑 m₀ P i = 0) := by
  by_cases hi : subset_family_condition p 𝓑 i
  · have wed_100 : block_vertex_weight p e 𝓑 m₀ P i = P * ((weighted_incidence_count p e 𝓑 i - m₀) / P) := by
      simp only [block_vertex_weight, hi, ↓reduceIte]
    rw [wed_100]
    have h1 := Nat.div_add_mod (weighted_incidence_count p e 𝓑 i - m₀) P
    have h2 := Nat.mod_lt (weighted_incidence_count p e 𝓑 i - m₀) hP
    exact ⟨Dvd.intro _ rfl, Nat.mul_div_le _ _, fun _ => by omega, fun h => absurd hi h⟩
  · have wed_100 : block_vertex_weight p e 𝓑 m₀ P i = 0 := by simp only [block_vertex_weight, hi, ↓reduceIte]
    rw [wed_100]
    exact ⟨dvd_zero _, Nat.zero_le _, fun h => absurd h hi, fun _ => rfl⟩

private theorem same_label_and_reachable {I : Finset ι} (hI : I ∈ 𝓑) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hl : subset_family_condition p 𝓑 i) : p j = p i ∧ (block_graph p 𝓑).Reachable i j := by
  have hpj : p j = p i := by
    by_contra h
    exact hl.2 ⟨i, SimpleGraph.Reachable.refl _, I, hI, hi, j, hj, h⟩
  exact ⟨hpj, reachable_of_same_label hI hi hj hpj.symm⟩

public theorem finite_family_property_1 : multivariate_form_condition := by
  intro ι _ _ p e 𝓑 B m₀ P hP hB
  have hle : ∀ i, block_vertex_weight p e 𝓑 m₀ P i ≤ e i := fun i =>
    (periodic_offset_spec (e := e) (m₀ := m₀) hP i).2.1.trans
      ((Nat.sub_le _ _).trans ((reachable_minimum_spec i).2 i (SimpleGraph.Reachable.refl _)))
  refine ⟨fun i => e i - block_vertex_weight p e 𝓑 m₀ P i, fun i => ⟨Nat.sub_le _ _, ?_, fun hlt => ?_⟩,
    fun i hp => ?_, fun I hI => ?_⟩ <;> dsimp only at *
  · rw [Nat.sub_sub_self (hle i)]
    exact (periodic_offset_spec hP i).1
  · obtain ⟨-, h2, -, h4⟩ := periodic_offset_spec (e := e) (m₀ := m₀) hP i
    have hl : subset_family_condition p 𝓑 i := by
      by_contra h
      have := h4 h
      omega
    have stable_subspace_of_commuting_span := (reachable_minimum_spec (p := p) (e := e) (𝓑 := 𝓑) i).2 i (SimpleGraph.Reachable.refl _)
    exact ⟨by omega, hl.1⟩
  · by_cases ha : index_family_condition p 𝓑 i
    · have h1 := exponent_lt_card_mul hB hp ha
      have h2 := (periodic_offset_spec (e := e) (m₀ := m₀) hP i).2.2.2 fun h => h.2 ha
      omega
    · have hl : subset_family_condition p 𝓑 i := ⟨hp, ha⟩
      obtain ⟨-, -, h3, -⟩ := periodic_offset_spec (e := e) (m₀ := m₀) hP i
      have h3 := h3 hl
      obtain ⟨j, hj, h_le_7686⟩ := (reachable_minimum_spec (e := e) i).1
      have h4 := exponent_le_of_reachable hB hj hp
      have h5 : (Fintype.card ι - 1) * B ≤ Fintype.card ι * B :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
  · by_cases hei_109 : ∃ i ∈ I, subset_family_condition p 𝓑 i
    · obtain ⟨i₀, hi₀, hl₀⟩ := hei_109
      refine ⟨block_vertex_weight p e 𝓑 m₀ P i₀, fun i hi => ⟨?_, fun _ j hj => ?_⟩⟩
      · rw [normalized_exponent_eq_of_reachable (same_label_and_reachable hI hi₀ hi hl₀).2]
        have := hle i
        omega
      · rw [(same_label_and_reachable hI hi₀ hj hl₀).1, (same_label_and_reachable hI hi₀ hi hl₀).1]
    · refine ⟨0, fun i hi => ⟨?_, fun h => absurd h (lt_irrefl 0)⟩⟩
      rw [(periodic_offset_spec (e := e) (m₀ := m₀) hP i).2.2.2 fun hl => hei_109 ⟨i, hi, hl⟩]
      simp

end w_arith.Roth_1.Subspace_1
