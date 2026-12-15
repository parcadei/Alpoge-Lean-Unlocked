module
public import P.DedekindIntegralityCondition_M09629
public import P.ReducedPeriodEntry_M52602
public import P.PoleEqReductionInv_M49272
public import P.MemMapRangeIffCoeffMem_M39503

@[expose] public section

noncomputable section

namespace Corollaries_1.Curves_1

open NumberField Module Polynomial IntermediateField w_arith.V Finset

namespace specialized_entry_filtration_bound

section h_arg_6033

variable {R F : Type} [Field R] [Field F] (z : FieldValuedPoint R F)

private theorem val_eq_hom_of_mem {a : R} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [FieldValuedPoint.val, h]

private theorem has_value_at_add {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, val_eq_hom_of_mem z (z.A.add_mem ha hb), ← map_add]
  rfl

private theorem residue_congr_mul {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, val_eq_hom_of_mem z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem val_flip_signs {a : R} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z (z.A.neg_mem ha), ← map_neg]
  rfl

private theorem place_val_zero : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem val_100 : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z z.A.one_mem, ← map_one z.φ]
  rfl

private theorem place_val_linear_combination {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ z.A) :
    ∑ i ∈ s, f i ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨z.A.zero_mem, by simpa using place_val_zero z⟩
  | insert i s hi ih =>
    have h' := ih fun j hj => h j (mem_insert_of_mem hj)
    have hi' := h i (mem_insert_self i s)
    rw [sum_insert hi, sum_insert hi]
    exact ⟨z.A.add_mem hi' h'.1, by rw [has_value_at_add z hi' h'.1, h'.2]⟩

end h_arg_6033

section Pullback

variable {F R M : Type} [Field F] [CharZero F] [Field R] [CharZero R] [Algebra F R]

private def restrict_filtration_scalars (z : FieldValuedPoint R F) (hc : ∀ c : F, algebraMap F R c ∈ z.A ∧ z.val (algebraMap F R c) = c)
    {L : ℕ} (S : WeightedRingFiltration F M L) : WeightedRingFiltration R M L where
  V α ρ l := {a | a ∈ z.A ∧ z.val a ∈ S.V α ρ l}
  mono α ρ ρ' l l' hρ hl a ha := ⟨ha.1, S.mono α ρ ρ' l l' hρ hl ha.2⟩
  zero_mem α ρ l := ⟨z.A.zero_mem, by rw [place_val_zero]; exact S.zero_mem α ρ l⟩
  one_mem := ⟨z.A.one_mem, by rw [val_100]; exact S.one_mem⟩
  neg_mem α ρ l a ha := ⟨z.A.neg_mem ha.1, by rw [val_flip_signs z ha.1]; exact S.neg_mem α ρ l _ ha.2⟩
  add_mem α ρ l a b ha hb :=
    ⟨z.A.add_mem ha.1 hb.1, by rw [has_value_at_add z ha.1 hb.1]; exact S.add_mem α ρ l _ _ ha.2 hb.2⟩
  mul_mem α β ρ ρ' l l' a b ha hb :=
    ⟨z.A.mul_mem ha.1 hb.1, by rw [residue_congr_mul z ha.1 hb.1]; exact S.mul_mem α β ρ ρ' l l' _ _ ha.2 hb.2⟩
  inv_mem j hj := by
    have h := hc ((j : ℚ)⁻¹ : F)
    have e : algebraMap ℚ R (j : ℚ)⁻¹ = algebraMap F R ((j : ℚ)⁻¹ : F) := by simp
    refine ⟨e ▸ h.1, ?_⟩
    rw [e, h.2]
    simpa using S.inv_mem j hj

end Pullback

section arithmetic_dedekind_polynomial_condition

private theorem iterate_derivation_sum_1 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (δ : Derivation R A A)
    (n : ℕ) {ι : Type} (s : Finset ι) (f : ι → A) : δ^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, δ^[n] (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

private theorem iterate_derivation_mul_constant {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) {c : A} (hc : δ c = 0) (n : ℕ) (u : A) : δ^[n] (u * c) = δ^[n] u * c := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Derivation.leibniz, hc, smul_zero, zero_add,
      smul_eq_mul, mul_comm c, ih]

private theorem inv_factorial_mem_filtration {R M : Type} [Field R] [CharZero R] {L : ℕ} (S : WeightedRingFiltration R M L) {j : ℕ}
    (hj : j ≤ L) : (j.factorial : R)⁻¹ ∈ S.V 0 0 j := by
  induction j with
  | zero => simpa using S.one_mem
  | succ j ih =>
    have h1 := S.inv_mem (j + 1) hj
    have h := S.mul_mem _ _ _ _ _ _ _ _ (ih (by omega)) h1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
    simpa using h

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : Med_100 F K} {M : Type} [DecidableEq M]
  (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M))

private theorem partial_derivative_adjoin_left_zero (l : M) {u : P.L} (hu : u ∈ P.fg_adjoin_and_is_transcendence_basis (Set.range Sum.inl)) :
    P.pd (.inr l) u = 0 := by
  induction hu using IntermediateField.adjoin_induction with
  | mem u hu =>
    simp only [Set.mem_iUnion, Set.mem_range] at hu
    obtain ⟨_, ⟨j, rfl⟩, f, rfl⟩ := hu
    rw [P.partial_coordinate]
    simp
  | algebraMap c => exact Derivation.map_algebraMap _ _
  | add u v _ _ hu wed_100 => rw [map_add, hu, wed_100, add_zero]
  | inv u _ h => rw [Derivation.leibniz_inv, h, smul_zero]
  | mul u v _ _ h₁ h₂ => rw [Derivation.leibniz, h₁, h₂, smul_zero, smul_zero, add_zero]

private theorem iterate_partial_coordinate (i : M) (f : K) (r : ℕ) :
    (P.pd (.inr i))^[r] (P.x (.inr i) f) = P.x (.inr i) ((⇑𝓑.D)^[r] f) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, P.partial_coordinate, ↓reduceIte]

private theorem derivative_eq_inverse_matrix_entry (a j : 𝓑.sta_100) :
    exists_integral_curve_on_compact P a (P.x (.inl j) 𝓑.t) = (Matrix.of fun j b => exi_110 P (.inl j) b)⁻¹ a j := by
  simp only [exists_integral_curve_on_compact, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul, P.partial_coordinate,
    Sum.inl.injEq, 𝓑.derivation_eq, map_one]
  simp

private theorem derivative_inverse_matrix_formula (l : M) (j : 𝓑.sta_100) (n : ℕ) :
    (P.pd (.inr l))^[n] (derivation_embedding_entry P l j) = ∑ a, P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a)) *
      (Matrix.of fun j b => exi_110 P (.inl j) b)⁻¹ a j := by
  rw [derivation_embedding_entry, iterate_derivation_sum_1]
  refine sum_congr rfl fun a _ => ?_
  rw [derivative_eq_inverse_matrix_entry, iterate_derivation_mul_constant _ (partial_derivative_adjoin_left_zero P l (valuation_normalization_3.inl_coordinate_mem_adjoin P a j)), exi_110,
    iterate_partial_coordinate]

end arithmetic_dedekind_polynomial_condition

section Values

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : Med_100 F K} {y : K} {H : ℝ}
  {q : 𝓑.sta_100 → poi_100 F K} {M : Type} [DecidableEq M] {x : M → poi_100 F K} {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)}
  {z : FieldValuedPoint P.L F}

private theorem standard_monomial_mem_2 (hPl : ∀ j, Int_103 𝓑 y H (q j)) (j : 𝓑.sta_100) (b : 𝓑.sta_100) : 𝓑.s b ∈ (q j).1 := by
  have ht := ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have hd := ((hPl j).2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  exact mul_mem (pow_mem ht _) hd

private theorem algebraic_size_matrix_entry (hPl : ∀ j, Int_103 𝓑 y H (q j)) (hN : Moc_102 𝓑 q) (hz : CompatiblePointEvaluation P z (Sum.elim q x))
    (a j : 𝓑.sta_100) : (Matrix.of fun j b => exi_110 P (.inl j) b)⁻¹ a j ∈ z.A ∧
      z.val ((Matrix.of fun j b => exi_110 P (.inl j) b)⁻¹ a j) = monomial_evaluation_matrix 𝓑 q a j := by
  have hm : ∀ j b, exi_110 P (.inl j) b ∈ z.A := fun j b => (hz.mem (.inl j) _ (standard_monomial_mem_2 hPl j b)).1
  let N : Matrix 𝓑.sta_100 𝓑.sta_100 z.A := Matrix.of fun j b => ⟨exi_110 P (.inl j) b, hm j b⟩
  have hN' : (Matrix.of fun j b => exi_110 P (.inl j) b) = z.A.subtype.mapMatrix N := by
    ext
    rfl
  have hV : z.φ.mapMatrix N = Matrix.of fun j b => value_1 (q j) (𝓑.s b) := by
    ext j b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    show z.φ ⟨exi_110 P (.inl j) b, hm j b⟩ = _
    rw [← val_eq_hom_of_mem z (hm j b)]
    exact (hz.mem (.inl j) _ (standard_monomial_mem_2 hPl j b)).2
  have h_loc_17015 : z.φ N.det = (Matrix.of fun j b => value_1 (q j) (𝓑.s b)).det := by
    rw [RingHom.map_det, hV]
  have h_le_1245 : (N.det : P.L) ∈ z.A := N.det.2
  have has_matrix_derivative_at_ratio : z.val (N.det : P.L) ≠ 0 := by
    rw [val_eq_hom_of_mem z h_le_1245]
    exact h_loc_17015 ▸ hN.2.2
  have eva_108 : (N.det : P.L) ≠ 0 := fun h => has_matrix_derivative_at_ratio (by rw [h, place_val_zero])
  have h_loc_24839 : (N.det : P.L)⁻¹ ∈ z.A := hz.inv _ h_le_1245 has_matrix_derivative_at_ratio
  have h_mem_1742 : z.val ((N.det : P.L)⁻¹) = (z.φ N.det)⁻¹ := by
    have h1 : z.val ((N.det : P.L)⁻¹ * N.det) = 1 := by rw [inv_mul_cancel₀ eva_108]; exact val_100 z
    rw [residue_congr_mul z h_loc_24839 h_le_1245, val_eq_hom_of_mem z h_le_1245] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hentry : (Matrix.of fun j b => exi_110 P (.inl j) b)⁻¹ a j = (N.det : P.L)⁻¹ * (N.adjugate a j : P.L) := by
    rw [hN', Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.smul_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rfl
  have h_loc_1666 : (N.adjugate a j : P.L) ∈ z.A := (N.adjugate a j).2
  rw [hentry]
  refine ⟨z.A.mul_mem h_loc_24839 h_loc_1666, ?_⟩
  rw [residue_congr_mul z h_loc_24839 h_loc_1666, h_mem_1742, val_eq_hom_of_mem z h_loc_1666, monomial_evaluation_matrix, Matrix.inv_def, ← hV,
    ← RingHom.map_adjugate, ← RingHom.map_det, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    smul_eq_mul, Ring.inverse_eq_inv']

end Values

private theorem mem_filtration_of_le {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} (S : WeightedRingFiltration R M L) {a : R}
    {α α' : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} (h : a ∈ S.V α ρ l) (hα : α = α') (hρ : ρ ≤ ρ') (hl : l ≤ l') :
    a ∈ S.V α' ρ' l' :=
  hα ▸ S.mono α ρ ρ' l l' hρ hl h

private theorem value_linear_combination {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (uniform_number_field_tuple_estimate : ded_100)
    (O : poi_100 F K) {ι : Type} (s : Finset ι) (f : ι → K) (c : ι → F) (hf : ∀ i, f i ∈ O.1) :
    value_1 O (∑ i ∈ s, f i * algebraMap F K (c i)) = ∑ i ∈ s, value_1 O (f i) * c i := by
  obtain ⟨φ, hφ, hc, -⟩ := (uniform_number_field_tuple_estimate F K).1 O
  have hmem : ∑ i ∈ s, f i * algebraMap F K (c i) ∈ O.1 := sum_mem fun i _ => mul_mem (hf i) (O.2.1 _)
  have e : (⟨_, hmem⟩ : O.1) = ∑ i ∈ s, (⟨f i, hf i⟩ : O.1) * ⟨algebraMap F K (c i), O.2.1 _⟩ := by
    ext
    simp
  rw [← hφ ⟨_, hmem⟩, e, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, hφ, hφ, hc]

end specialized_entry_filtration_bound

open specialized_entry_filtration_bound in
theorem subfield_degree_condition_holds : specialized_entry_filtration_bound := by
  intro uniform_number_field_tuple_estimate h_arg_1151 F K _ _ _ _ 𝓑 y H q Γ M _ _ x L S P z Y e Φ hPl hN hΓ hx hz hT he hΦ l n a b four_mul_sq_le_size
  classical
  let S' := restrict_filtration_scalars z hz.const S
  change Φ.exists_local_integral_matrix (Y.coordinate_pow_mem_of_homogeneous_system l n) a b ∈ S'.V _ _ _
  have h_loc_11490 : ∀ {f : K}, f ∈ Γ → ∀ r : ℕ, (⇑𝓑.D)^[r] f ∈ (x l).1 := by
    intro f hf r
    induction r with
    | zero => exact (hT.deriv l f hf).1
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact hx l _ ih
  have has_deriv_at_radial_eval : ∀ {f : K}, f ∈ Γ → ∀ {r : ℕ}, r ≤ L →
      P.x (.inr l) ((⇑𝓑.D)^[r] f) ∈ S'.V (Pi.single l (r : ℤ)) 1 0 := by
    intro f hf r hr
    obtain ⟨hA, wed_100⟩ := hz.mem (.inr l) _ (h_loc_11490 hf r)
    exact ⟨hA, by rw [wed_100]; exact (hT.deriv l f hf).2 r hr⟩
  have hcst : ∀ {c : F}, per_100 𝓑 q c → c ∈ S.V 0 1 0 := by
    intro c hc
    have hf := hΓ.2.2.2.2.2 c hc
    have h := (hT.deriv l _ hf).2 0 (Nat.zero_le _)
    rw [Function.iterate_zero, id, ((uniform_number_field_tuple_estimate F K).1 (x l)).choose_spec.2.1 c] at h
    simpa using h
  have bounded_field_representation_one : (1 : P.L) ∈ S'.V (Pi.single l 1) 1 0 := by
    have h := has_deriv_at_radial_eval hΓ.1 (r := 1) (by omega)
    simpa [𝓑.derivation_eq] using h
  have hK : ∀ j, Φ.exists_local_integral_matrix (Y.kernel (.inl j)) a b ∈ S'.V 0 1 0 := by
    intro j
    rw [hΦ]
    obtain ⟨φ, hφ, hc, hinv⟩ := (uniform_number_field_tuple_estimate F K).1 (q j)
    have ht := ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
    have hE : algebraMap F K (e : F) ∈ (q j).1 := (q j).2.1 _
    have hden : algebraMap F K (e : F) - 𝓑.t ∈ (q j).1 := sub_mem hE ht
    have h_loc_17015 : value_1 (q j) (algebraMap F K (e : F) - 𝓑.t) ≠ 0 := by
      have e1 : (⟨_, hden⟩ : (q j).1) = ⟨_, hE⟩ - ⟨𝓑.t, ht⟩ := rfl
      rw [← hφ ⟨_, hden⟩, e1, map_sub, hφ, hφ, hc]
      exact sub_ne_zero.2 (hN.2.1 j e he).symm
    have hnum : ∑ l', 𝓑.dual l' * algebraMap F K ((𝓑.table l' b a).eval (e : F)) ∈ (q j).1 :=
      sum_mem fun l' _ => mul_mem ((hPl j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l', rfl⟩)))).1 ((q j).2.1 _)
    have hf : reduced_period_entry 𝓑 e a b ∈ (q j).1 := by
      rw [reduced_period_entry, div_eq_mul_inv]
      exact mul_mem hnum (hinv _ h_loc_17015)
    obtain ⟨hA, wed_100⟩ := hz.mem (.inl j) _ hf
    refine ⟨hA, ?_⟩
    rw [wed_100]
    exact hcst (Or.inl ⟨j, _, Or.inr (Or.inr (Or.inr ⟨e, he, a, b, rfl⟩)), rfl⟩)
  have commuting_matrix_polynomial_relation : ∀ j, (P.pd (.inr l))^[n] (derivation_embedding_entry P l j) ∈ S'.V (Pi.single l (n : ℤ)) 1 0 := by
    intro j
    rw [derivative_inverse_matrix_formula]
    have hs : ∀ a', (⇑𝓑.D)^[n] (𝓑.s a') ∈ (x l).1 := fun a' => h_loc_11490 (hΓ.2.2.1 a') n
    have h_loc_5629 : ∀ a', P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) ∈ z.A ∧
        z.val (P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a'))) = value_1 (x l) ((⇑𝓑.D)^[n] (𝓑.s a')) :=
      fun a' => hz.mem (.inr l) _ (hs a')
    have hmem : ∀ a' ∈ (univ : Finset 𝓑.sta_100), P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) *
        (Matrix.of fun j b => exi_110 P (.inl j) b)⁻¹ a' j ∈ z.A :=
      fun a' _ => z.A.mul_mem (h_loc_5629 a').1 (algebraic_size_matrix_entry hPl hN hz a' j).1
    obtain ⟨hsA, intermediate_field_valuation_condition_holds_3⟩ := place_val_linear_combination z _ _ hmem
    refine ⟨hsA, ?_⟩
    rw [intermediate_field_valuation_condition_holds_3]
    have h_loc_21795 : (⇑𝓑.D)^[n] (standard_monomial_point_value 𝓑 q j) =
        ∑ a', (⇑𝓑.D)^[n] (𝓑.s a') * algebraMap F K (monomial_evaluation_matrix 𝓑 q a' j) := by
      rw [standard_monomial_point_value, iterate_derivation_sum_1]
      refine sum_congr rfl fun a' _ => ?_
      rw [mul_comm, iterate_derivation_mul_constant _ (Derivation.map_algebraMap _ _)]
    have com_102 : ∑ a', z.val (P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) *
        (Matrix.of fun j b => exi_110 P (.inl j) b)⁻¹ a' j) = value_1 (x l) ((⇑𝓑.D)^[n] (standard_monomial_point_value 𝓑 q j)) := by
      rw [h_loc_21795, value_linear_combination uniform_number_field_tuple_estimate (x l) _ _ _ hs]
      refine sum_congr rfl fun a' _ => ?_
      rw [residue_congr_mul z (h_loc_5629 a').1 (algebraic_size_matrix_entry hPl hN hz a' j).1, (h_loc_5629 a').2, (algebraic_size_matrix_entry hPl hN hz a' j).2]
    rw [com_102]
    exact (hT.deriv l _ (hΓ.2.2.2.1 j).1).2 n (by omega)
  have hentry := congrFun (congrFun (w_arith.tower_pairing_criterion.iterate_partial_kernel F K 𝓑 M P Y e Φ l n) a) b
  rw [hentry]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Rat.smul_def]
  push_cast
  have hsplit : (P.pd (.inr l))^[n] (Φ.exists_local_integral_matrix (Y.kernel (.inr l)) a b) -
      ∑ j, (P.pd (.inr l))^[n] (derivation_embedding_entry P l j) * Φ.exists_local_integral_matrix (Y.kernel (.inl j)) a b =
      (P.pd (.inr l))^[n] (Φ.exists_local_integral_matrix (Y.kernel (.inr l)) a b) * 1 +
        -∑ j, (P.pd (.inr l))^[n] (derivation_embedding_entry P l j) * Φ.exists_local_integral_matrix (Y.kernel (.inl j)) a b * 1 := by
    simp [sub_eq_add_neg]
  rw [hsplit]
  have hA : (P.pd (.inr l))^[n] (Φ.exists_local_integral_matrix (Y.kernel (.inr l)) a b) * 1 ∈
      S'.V (Pi.single l ((n : ℤ) + 1)) 3 (Fintype.card 𝓑.sta_100) := by
    rw [hΦ, iterate_partial_coordinate]
    exact mem_filtration_of_le S' (S'.mul_mem _ _ _ _ _ _ _ _ (has_deriv_at_radial_eval (hΓ.2.2.2.2.1 e he a b) (r := n) (by omega)) bounded_field_representation_one)
      (Pi.single_add l _ _).symm (by norm_num) (by omega)
  have hB : ∑ j, (P.pd (.inr l))^[n] (derivation_embedding_entry P l j) * Φ.exists_local_integral_matrix (Y.kernel (.inl j)) a b * 1 ∈
      S'.V (Pi.single l ((n : ℤ) + 1)) 3 (Fintype.card 𝓑.sta_100) := by
    have h := (h_arg_1151 P.L M L S').1 𝓑.sta_100 univ
      (fun j => (P.pd (.inr l))^[n] (derivation_embedding_entry P l j) * Φ.exists_local_integral_matrix (Y.kernel (.inl j)) a b * 1)
      (Pi.single l (n : ℤ) + 0 + Pi.single l 1) 3 0 (Fintype.card 𝓑.sta_100)
      (by rw [card_univ]; exact (Nat.lt_two_pow_self).le)
      (fun j _ => mem_filtration_of_le S' (S'.mul_mem _ _ _ _ _ _ _ _ (S'.mul_mem _ _ _ _ _ _ _ _ (commuting_matrix_polynomial_relation j) (hK j)) bounded_field_representation_one)
        rfl (by norm_num) le_rfl)
    exact mem_filtration_of_le S' h (by rw [add_zero, ← Pi.single_add]) le_rfl (by omega)
  have hsum := S'.add_mem _ _ _ _ _ hA (S'.neg_mem _ _ _ _ hB)
  have hfac := inv_factorial_mem_filtration S' (j := n) (by omega)
  exact mem_filtration_of_le S' (S'.mul_mem _ _ _ _ _ _ _ _ hfac hsum) (zero_add _) (by norm_num) (by omega)

end Corollaries_1.Curves_1
