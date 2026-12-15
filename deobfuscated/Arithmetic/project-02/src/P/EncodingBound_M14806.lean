import P.ExistsQuarticDecomposition_M03780
noncomputable section
namespace w_arith.EffectiveForm_1
namespace MultivariateRelations
open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable

theorem bounded_locus_condition.mono {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : bounded_locus_condition b R) (hb : b ≤ b') : bounded_locus_condition b' R :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE.trans hb, hR⟩

def tensor_family_condition (LocalSubgroupData : ℕ → ℕ) : Prop := ∀ (β : Type) [Primcodable β] (l : List β) (b : ℕ), l.length ≤ b →
  (∀ a ∈ l, encode a ≤ b) → encode l ≤ LocalSubgroupData b

theorem bounded_locus_const (V : Type) (p : Prop) :
    bounded_locus_condition (encode ([[(false, [])]] : List Sea_100)) fun _ : V → ℂ => p := by
  by_cases hp : p
  · exact ⟨[], fun _ => none, by simp, fun y => ⟨fun _ => ⟨fun _ => 0, by simp⟩, fun _ => hp⟩⟩
  · refine ⟨[[(false, [])]], fun _ => none, le_rfl, fun y => ⟨fun h => absurd h hp, fun ⟨z, hz⟩ => ?_⟩⟩
    have := hz _ List.mem_cons_self
    simp [Sea_100.val] at this

theorem bounded_locus_neg {N : List Sea_100 → List Sea_100} (hN : ∀ E x, ¬siegel_scale_estimate E x ↔ siegel_scale_estimate (N E) x) {uniform_transform_bound_3 : ℕ → ℕ}
    (h_le_4422 : ∀ a b, encode a ≤ b → encode (N a) ≤ uniform_transform_bound_3 b) (V : Type) (R : (V → ℂ) → Prop) (b : ℕ)
    (h : bounded_locus_condition b R) : bounded_locus_condition (uniform_transform_bound_3 b) fun y => ¬R y := by
  obtain ⟨E, v, hE, hR⟩ := h
  exact ⟨N E, v, h_le_4422 E b hE, fun y => (not_congr (hR y)).trans (hN E _)⟩

theorem bounded_locus_indexed_family {A : List (List Sea_100) → List Sea_100} (hA : ∀ L x, search_family_condition L x ↔ siegel_scale_estimate (A L) x) {fib_100 : ℕ → ℕ}
    (h_mem_251 : ∀ a b, encode a ≤ b → encode (A a) ≤ fib_100 b) {LocalSubgroupData : ℕ → ℕ} (h_loc_20603 : tensor_family_condition LocalSubgroupData)
    (V J : Type) [Finite J] (R : J → (V → ℂ) → Prop) (b : ℕ) (blo_104 : Nat.card J ≤ b) (h : ∀ j, bounded_locus_condition b (R j)) :
    bounded_locus_condition (fib_100 (LocalSubgroupData b)) fun y => ∀ j, R j y := by
  classical
  choose E v hE hR using h
  let e : J ≃ Fin (Nat.card J) := Finite.equivFin J
  obtain ⟨L, hL⟩ : ∃ L, L = List.ofFn fun k : Fin (Nat.card J) => E (e.symm k) := ⟨_, rfl⟩
  let v' : ℕ → Option V := fun m =>
    if h : m.unpair.1 < Nat.card J then v (e.symm ⟨_, h⟩) m.unpair.2 else none
  refine ⟨A L, v', h_mem_251 L _ (h_loc_20603 _ L b (by simpa [hL] using blo_104) fun a ha => ?_), fun y => ?_⟩
  · rw [hL] at ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
    exact hE _
  · have key : ∀ k (hk : k < Nat.card J),
        (siegel_scale_estimate (L.getD k []) fun i => (v' (Nat.pair k i)).elim 0 y) ↔ R (e.symm ⟨k, hk⟩) y := by
      intro k hk
      rw [hL, get_d_of_fn _ _ hk, hR]
      have : (fun i => (v' (Nat.pair k i)).elim 0 y) = fun i => (v (e.symm ⟨k, hk⟩) i).elim 0 y :=
        funext fun i => by simp [v', hk]
      rw [this]
    rw [← hA]
    unfold search_family_condition
    have hlen : L.length = Nat.card J := by rw [hL, List.length_ofFn]
    simp only [hlen, List.mem_range]
    constructor
    · exact fun hy k hk => (key k hk).2 (hy _)
    · intro hy j
      have := (key (e j) (e j).2).1 (hy _ (e j).2)
      simpa using this

theorem scale_estimate_of_growth_duality (T : GrowthDualityHypotheses) {LocalSubgroupData : ℕ → ℕ} (h_loc_20603 : tensor_family_condition LocalSubgroupData) {Z : Sea_100 → List Sea_100}
    (int_109 : ∀ c x, aeval x (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) c) = 0 ↔ siegel_scale_estimate (Z c) x) {matrix_transformation_group : ℕ → ℕ}
    (h_iff_52 : ∀ a b, encode a ≤ b → encode (Z a) ≤ matrix_transformation_group b) (V : Type) (p : MvPolynomial V ℤ) (b : ℕ)
    (hp : primrec_homogeneous_vanishing_bound p ≤ b) : bounded_locus_condition (matrix_transformation_group (LocalSubgroupData (b + (LocalSubgroupData (b * b + b) + 2) ^ 2))) fun y => aeval y p = 0 := by
  classical
  have level_ne_one : exists_quartic_decomposition p ≤ b := by unfold primrec_homogeneous_vanishing_bound at hp; unfold exists_quartic_decomposition; omega
  have exists_weighted_homogeneous_monic_relation : p.totalDegree ≤ b := by unfold primrec_homogeneous_vanishing_bound at hp; omega
  let g : Fin p.vars.card → V := fun k => (p.vars.equivFin.symm k).1
  have gi : Function.Injective g := fun k k' h => p.vars.equivFin.symm.injective (Subtype.ext h)
  obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range p g gi
    (fun a ha => ⟨p.vars.equivFin ⟨a, ha⟩, by simp [g]⟩)
  let φ : V → ℕ := fun a => if h : a ∈ p.vars then (p.vars.equivFin ⟨a, h⟩ : ℕ) else 0
  have hφg : φ ∘ g = Fin.val := funext fun k => by simp [φ, g]
  have hf : rename Fin.val q = rename φ p := by
    calc rename Fin.val q = rename (φ ∘ g) q := by rw [hφg]
      _ = rename φ (rename g q) := (rename_rename g φ q).symm
      _ = rename φ p := by rw [hq]
  obtain ⟨r, hr, hlen, h_monic_17⟩ := (T.code [] []).2.2.2.2.2.2 (rename Fin.val q)
  let v : ℕ → Option V := fun k => if h : k < p.vars.card then some (g ⟨k, h⟩) else none
  refine ⟨Z r, v, h_iff_52 r _ ?_, fun y => ?_⟩
  · have hn : p.vars.card ≤ b * b :=
      (vars_card_le_size_mul_degree p).trans (Nat.mul_le_mul level_ne_one exists_weighted_homogeneous_monic_relation)
    have hfd : (rename Fin.val q).totalDegree ≤ b := by rw [hf]; exact (totalDegree_rename_le _ _).trans exists_weighted_homogeneous_monic_relation
    have h_loc_14562 : r.length ≤ b := by
      rw [hlen]
      have := polynomial_size_rename_le φ p
      rw [← hf] at this
      exact this.trans level_ne_one
    refine h_loc_20603 _ r _ (by omega) fun m hm => ?_
    have hd := h_monic_17 m hm
    have hml : m.2.length ≤ b := by
      have := le_totalDegree hd
      rw [show ((m.2 : Multiset ℕ).toFinsupp.sum fun _ e => e) = (m.2 : Multiset ℕ).toFinsupp.sum fun _ => id
        from rfl, Multiset.toFinsupp_sum_eq, Multiset.coe_card] at this
      omega
    have hmi : ∀ i ∈ m.2, encode i ≤ b * b + b := by
      intro i hi
      rw [encode_nat]
      have wed_100 : i ∈ (rename Fin.val q).vars :=
        (mem_vars_iff_mem_support i).2 ⟨_, hd, by simpa [Multiset.toFinsupp_support] using hi⟩
      rw [hf] at wed_100
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (vars_rename φ p wed_100)
      have : φ a < p.vars.card := by simp only [φ, ha, dite_true]; exact Fin.isLt _
      omega
    have h2 := h_loc_20603 ℕ m.2 (b * b + b) (by nlinarith) hmi
    have h3 := encode_pair_le_sq m.1 m.2
    have h4 := encode_bool_le_one m.1
    have h5 : (encode m.1 + encode m.2 + 1) ^ 2 ≤ (LocalSubgroupData (b * b + b) + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : encode m = encode (m.1, m.2) := rfl
    omega
  · rw [← int_109 r]
    change aeval y p = 0 ↔ aeval (fun i => (v i).elim 0 y) (Sea_100.val X r) = 0
    have hy : aeval y p = aeval (y ∘ g) q := by rw [← aeval_rename, hq]
    rw [hr, aeval_rename, hy]
    have : (fun i => (v i).elim 0 y) ∘ Fin.val = y ∘ g := funext fun k => by simp [v, k.2]
    rw [this]

theorem encoding_bound {LocalSubgroupData : ℕ → ℕ} (h_loc_20603 : tensor_family_condition LocalSubgroupData) (E : List Sea_100) (s : List (Option (Bool × ℕ))) (b : ℕ)
    (hE : encode E ≤ b) (hs : s.length ≤ b) (ht : ∀ q ∈ s, ∀ t ∈ q, t.2 ≤ b) :
    encode ((E, s) : polynomial_variable_type) ≤ (b + LocalSubgroupData ((b + 2) ^ 2 + 1) + 1) ^ 2 := by
  have h1 := h_loc_20603 _ s ((b + 2) ^ 2 + 1) (by nlinarith) fun q hq => option_pair_encoding_bound q b (ht q hq)
  exact (encode_pair_le_sq E s).trans (Nat.pow_le_pow_left (by omega) 2)

theorem bounded_locus_change_variables (S : SearchEncodingBounds) {U : polynomial_variable_type → List Sea_100} (hU : ∀ a x, signed_trivariate_family a x ↔ siegel_scale_estimate (U a) x) {representation_unit_subgroup : ℕ → ℕ}
    (hGU : ∀ a b, encode a ≤ b → encode (U a) ≤ representation_unit_subgroup b) {LocalSubgroupData : ℕ → ℕ} (h_loc_20603 : tensor_family_condition LocalSubgroupData)
    (V W : Type) (R : (V ⊕ W → ℂ) → Prop) (b : ℕ) (h : bounded_locus_condition b R) :
    bounded_locus_condition (representation_unit_subgroup ((b + LocalSubgroupData ((b + 2) ^ 2 + 1) + 1) ^ 2)) fun y => ∃ a, R (Sum.elim y a) := by
  classical
  obtain ⟨E, v, hE, hR⟩ := h
  let kf : Option (V ⊕ W) → ℕ := fun o => if h : ∃ i, v i = o then Nat.find h else 0
  have exists_quadratic_killing_pairing_bound : ∀ i, kf (v i) ≤ i := fun i => by
    have h : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [kf, h, dite_true]; exact Nat.find_min' _ rfl
  have h_loc_6912 : ∀ i, v (kf (v i)) = v i := fun i => by
    have h : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [kf, h, dite_true]; exact Nat.find_spec h
  let sf : ℕ → Option (Bool × ℕ) := fun i => match v i with
    | some (Sum.inl _) => some (false, i)
    | some (Sum.inr _) => some (true, kf (v i))
    | none => none
  obtain ⟨s, hs⟩ : ∃ s, s = List.ofFn fun i : Fin (encode E) => sf i := ⟨_, rfl⟩
  let v' : ℕ → Option V := fun i => match v i with
    | some (Sum.inl a) => some a
    | _ => none
  refine ⟨U (E, s), v', hGU _ _ (encoding_bound h_loc_20603 E s b hE (by rw [hs, List.length_ofFn]; exact hE) ?_), fun y => ?_⟩
  · intro q hq t ht
    rw [hs] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    have hi : (i : ℕ) < b := lt_of_lt_of_le i.2 hE
    simp only [sf] at ht
    split at ht
    · simp at ht; rw [← ht]; exact hi.le
    · simp at ht; rw [← ht]; exact (exists_quadratic_killing_pairing_bound i).trans hi.le
    · simp at ht
  ·
    have pt : ∀ (z : ℕ → ℂ) (a : W → ℂ), (∀ i w, v i = some (Sum.inr w) → z (kf (v i)) = a w) →
        ∀ i < encode E, evaluate_sequence_instruction s (fun i => (v' i).elim 0 y) z i = (v i).elim 0 (Sum.elim y a) := by
      intro z a hza i hi
      have hsi : s.getD i none = sf i := by rw [hs, get_d_of_fn _ _ hi]
      unfold evaluate_sequence_instruction
      rw [hsi]
      rcases h_loc_18471 : v i with _ | a' | w
      · simp [sf, h_loc_18471]
      · simp [sf, v', h_loc_18471]
      · simp only [sf, h_loc_18471, Option.elim, Bool.cond_true, Sum.elim_inr]
        rw [← h_loc_18471]
        exact hza i w h_loc_18471
    rw [← hU]
    unfold signed_trivariate_family
    simp only [hR]
    constructor
    · rintro ⟨a, ha⟩
      let z : ℕ → ℂ := fun k => match v k with
        | some (Sum.inr w) => a w
        | _ => 0
      refine ⟨z, (generator_bound_iff_product_le S (pt z a fun i w hw => ?_)).2 ha⟩
      have hk := h_loc_6912 i
      rw [hw] at hk
      simp only [z, hw, hk]
    · rintro ⟨z, hz⟩
      exact ⟨fun w => z (kf (some (Sum.inr w))), (generator_bound_iff_product_le S (pt z _ fun i w hw => by rw [hw])).1 hz⟩

theorem bounded_locus_transform (S : SearchEncodingBounds) {U : polynomial_variable_type → List Sea_100} (hU : ∀ a x, signed_trivariate_family a x ↔ siegel_scale_estimate (U a) x) {representation_unit_subgroup : ℕ → ℕ}
    (hGU : ∀ a b, encode a ≤ b → encode (U a) ≤ representation_unit_subgroup b) {LocalSubgroupData : ℕ → ℕ} (h_loc_20603 : tensor_family_condition LocalSubgroupData)
    (V : Type) (R : (V → ℂ) → Prop) (e : V → ℕ) (b : ℕ) (h : bounded_locus_condition b R) (he : ∀ v, e v ≤ b) :
    ∃ E : List Sea_100, encode E ≤ representation_unit_subgroup ((b + LocalSubgroupData ((b + 2) ^ 2 + 1) + 1) ^ 2) ∧
      ∀ x : ℕ → ℂ, R (x ∘ e) ↔ siegel_scale_estimate E x := by
  obtain ⟨E, v, hE, hR⟩ := h
  obtain ⟨s, hs⟩ : ∃ s, s = List.ofFn fun i : Fin (encode E) => (v i).map fun a => (false, e a) := ⟨_, rfl⟩
  refine ⟨U (E, s), hGU _ _ (encoding_bound h_loc_20603 E s b hE (by rw [hs, List.length_ofFn]; exact hE) ?_), fun x => ?_⟩
  · intro q hq t ht
    rw [hs] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    obtain ⟨a, -, rfl⟩ := Option.mem_map.1 ht
    exact he a
  · have pt : ∀ z : ℕ → ℂ, ∀ i < encode E, evaluate_sequence_instruction s x z i = (v i).elim 0 (x ∘ e) := by
      intro z i hi
      unfold evaluate_sequence_instruction
      rw [hs, get_d_of_fn _ _ hi]
      cases v i <;> simp
    rw [← hU, hR]
    unfold signed_trivariate_family
    exact ⟨fun h => ⟨fun _ => 0, (generator_bound_iff_product_le S (pt _)).2 h⟩, fun ⟨z, hz⟩ => (generator_bound_iff_product_le S (pt z)).1 hz⟩

end MultivariateRelations
end w_arith.EffectiveForm_1
