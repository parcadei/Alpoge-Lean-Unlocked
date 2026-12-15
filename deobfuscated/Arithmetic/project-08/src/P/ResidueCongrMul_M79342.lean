module
public import P.ReducedPeriodEntry_M52602

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel Finset

section Values
variable {L L' F : Type} [Field L] [Field L'] [Field F]

private theorem val_eq_hom_of_mem {z : FieldValuedPoint L F} {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [FieldValuedPoint.val, h]

private theorem val_eq_hom (z : FieldValuedPoint L F) (y : z.A) : z.val (y : L) = z.φ y := val_eq_hom_of_mem y.2

private theorem has_value_at_add {z : FieldValuedPoint L F} {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_hom_of_mem (z.A.add_mem ha hb), val_eq_hom_of_mem ha, val_eq_hom_of_mem hb, ← map_add]; rfl

private theorem residue_congr_mul {z : FieldValuedPoint L F} {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem (z.A.mul_mem ha hb), val_eq_hom_of_mem ha, val_eq_hom_of_mem hb, ← map_mul]; rfl

private theorem val_flip_signs {z : FieldValuedPoint L F} {a : L} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [val_eq_hom_of_mem (z.A.neg_mem ha), val_eq_hom_of_mem ha, ← map_neg]; rfl

private theorem place_val_zero (z : FieldValuedPoint L F) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z.A.zero_mem, ← map_zero z.φ]; rfl

private theorem val_100 (z : FieldValuedPoint L F) : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z.A.one_mem, ← map_one z.φ]; rfl

private theorem map_inv_of_mem {z : FieldValuedPoint L F} {a : L} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A)
    (h0 : z.val a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have eva_108 : a ≠ 0 := by rintro rfl; exact h0 (place_val_zero z)
  have h := residue_congr_mul ha ha'
  rw [mul_inv_cancel₀ eva_108, val_100] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem det_mem_and_map_1 {ι : Type} [Fintype ι] [DecidableEq ι] (z : FieldValuedPoint L F) (N : Matrix ι ι L)
    (h : ∀ i j, N i j ∈ z.A) : z.val N.det = (Matrix.of fun i j => z.val (N i j)).det := by
  let N₀ : Matrix ι ι z.A := Matrix.of fun i j => ⟨N i j, h i j⟩
  have hN : N = z.A.subtype.mapMatrix N₀ := by ext i j; rfl
  have wed_100 : (Matrix.of fun i j => z.val (N i j)) = z.φ.mapMatrix N₀ := by
    ext i j; exact val_eq_hom_of_mem (h i j)
  rw [wed_100, ← RingHom.map_det, hN, ← RingHom.map_det]
  exact val_eq_hom z _

private theorem has_value_at_prod {ι : Type} [Fintype ι] (z : FieldValuedPoint L F) (f : ι → L) (h : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have hf : ∏ i, f i = z.A.subtype (∏ i, (⟨f i, h i⟩ : z.A)) := by rw [map_prod]; rfl
  rw [hf]
  refine (val_eq_hom z _).trans ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => (val_eq_hom_of_mem (h i)).symm

private def compatible_point_subring (z : FieldValuedPoint L F) (z' : FieldValuedPoint L' F) (ψ : L →+* L') : Subring L where
  carrier := {a | a ∈ z.A ∧ ψ a ∈ z'.A ∧ z'.val (ψ a) = z.val a}
  mul_mem' := fun {a b} ha hb => ⟨z.A.mul_mem ha.1 hb.1,
    by rw [map_mul]; exact z'.A.mul_mem ha.2.1 hb.2.1,
    by rw [map_mul, residue_congr_mul ha.2.1 hb.2.1, residue_congr_mul ha.1 hb.1, ha.2.2, hb.2.2]⟩
  one_mem' := ⟨z.A.one_mem, by rw [map_one]; exact z'.A.one_mem, by rw [map_one, val_100, val_100]⟩
  add_mem' := fun {a b} ha hb => ⟨z.A.add_mem ha.1 hb.1,
    by rw [map_add]; exact z'.A.add_mem ha.2.1 hb.2.1,
    by rw [map_add, has_value_at_add ha.2.1 hb.2.1, has_value_at_add ha.1 hb.1, ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨z.A.zero_mem, by rw [map_zero]; exact z'.A.zero_mem,
    by rw [map_zero, place_val_zero, place_val_zero]⟩
  neg_mem' := fun {a} ha => ⟨z.A.neg_mem ha.1, by rw [map_neg]; exact z'.A.neg_mem ha.2.1,
    by rw [map_neg, val_flip_signs ha.2.1, val_flip_signs ha.1, ha.2.2]⟩

private theorem mem_point_equalizer_iff {z : FieldValuedPoint L F} {z' : FieldValuedPoint L' F} {ψ : L →+* L'} {a : L} :
    a ∈ compatible_point_subring z z' ψ ↔ a ∈ z.A ∧ ψ a ∈ z'.A ∧ z'.val (ψ a) = z.val a := Iff.rfl

private theorem inv_mem_compatible_ring {z : FieldValuedPoint L F} {z' : FieldValuedPoint L' F} {ψ : L →+* L'}
    (hz : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) (hz' : ∀ a ∈ z'.A, z'.val a ≠ 0 → a⁻¹ ∈ z'.A)
    {a : L} (ha : a ∈ compatible_point_subring z z' ψ) (h0 : z.val a ≠ 0) : a⁻¹ ∈ compatible_point_subring z z' ψ := by
  obtain ⟨h1, h2, h3⟩ := mem_point_equalizer_iff.1 ha
  have h_loc_23187 : z'.val (ψ a) ≠ 0 := h3 ▸ h0
  have ist_101 := hz a h1 h0
  have ite_101 := hz' _ h2 h_loc_23187
  refine mem_point_equalizer_iff.2 ⟨ist_101, by rw [map_inv₀]; exact ite_101, ?_⟩
  rw [map_inv₀, map_inv_of_mem h2 ite_101 h_loc_23187, map_inv_of_mem h1 ist_101 h0, h3]

end Values

section Algebra

private theorem det_mem_subring_3 {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (S : Subring R) (A : Matrix ι ι R) (h : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  let A₀ : Matrix ι ι S := Matrix.of fun i j => ⟨A i j, h i j⟩
  have hA : A = S.subtype.mapMatrix A₀ := by ext i j; rfl
  rw [hA, ← RingHom.map_det]
  exact (A₀.det).2

private theorem inverse_entry_mem_subring {R ι : Type} [Field R] [Fintype ι] [DecidableEq ι] (S : Subring R)
    (A : Matrix ι ι R) (h : ∀ i j, A i j ∈ S) (hd : A.det⁻¹ ∈ S) (i j : ι) : A⁻¹ i j ∈ S := by
  let A₀ : Matrix ι ι S := Matrix.of fun i j => ⟨A i j, h i j⟩
  have hA : A.adjugate = S.subtype.mapMatrix A₀.adjugate := by
    rw [RingHom.map_adjugate]; congr 1
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hA]
  exact S.mul_mem hd (A₀.adjugate i j).2

private theorem map_matrix_inverse_entry {R R' ι : Type} [Field R] [Field R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R')
    (A : Matrix ι ι R) (i j : ι) : (f.mapMatrix A)⁻¹ i j = f (A⁻¹ i j) := by
  rw [Matrix.inv_def, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate]
  simp [Ring.inverse_eq_inv', map_inv₀]

private theorem finite_derivation_apply {k L ι : Type} [Field k] [Field L] [Algebra k L] (s : Finset ι)
    (c : ι → L) (d : ι → Derivation k L L) (g : L) :
    (∑ j ∈ s, c j • d j) g = ∑ j ∈ s, c j * d j g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply,
      Derivation.smul_apply, smul_eq_mul, ih]

private theorem derivation_mem_closure {k L : Type} [Field k] [Field L] [Algebra k L]
    (d : Derivation k L L) (s : Set L) (hs : ∀ g ∈ s, d g ∈ Subring.closure s) :
    ∀ g ∈ Subring.closure s, d g ∈ Subring.closure s := by
  intro g hg
  induction hg using Subring.closure_induction with
  | mem x hx => exact hs x hx
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [Derivation.map_one_eq_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private theorem mem_map_range_iff_coeff_mem {S σ : Type} [CommRing S] (R : Subring S) (p : MvPolynomial σ S) :
    p ∈ (MvPolynomial.map R.subtype).range ↔ ∀ β, p.coeff β ∈ R := by
  constructor
  · rintro ⟨p₀, rfl⟩ β
    rw [MvPolynomial.coeff_map]
    exact (p₀.coeff β).2
  · intro h
    refine ⟨∑ β ∈ p.support, MvPolynomial.monomial β ⟨p.coeff β, h β⟩, ?_⟩
    rw [map_sum]
    simp only [MvPolynomial.map_monomial]
    exact MvPolynomial.support_sum_monomial_coeff p

private theorem map_eval_substitution {R S A J : Type} [CommRing R] [CommRing S] [Fintype J] (f : R →+* S)
    (v : J → A → R) (H : MvPolynomial A R) :
    map_of_equiv_add_smul (fun j a => f (v j a)) (MvPolynomial.map f H) = MvPolynomial.map f
      (MvPolynomial.eval₂ MvPolynomial.C
        (fun a => ∑ j, MvPolynomial.C (v j a) * MvPolynomial.X j) H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [map_of_equiv_add_smul]
  | add p r hp hr =>
    simp only [map_of_equiv_add_smul] at hp hr ⊢
    rw [map_add, map_add, MvPolynomial.eval₂_add, map_add, hp, hr]
  | mul_X p a hp =>
    simp only [map_of_equiv_add_smul] at hp ⊢
    rw [map_mul, map_mul, MvPolynomial.eval₂_mul, map_mul, hp, MvPolynomial.map_X,
      MvPolynomial.aeval_X,
      MvPolynomial.eval₂_X]
    simp [map_sum]

private theorem coeff_projective_functional {L F A : Type} [Field L] [Field F] (z : FieldValuedPoint L F)
    (H : MvPolynomial A L)
    (β : A →₀ ℕ) : (projective_functional z H).coeff β = z.val (H.coeff β) := by
  classical
  rw [projective_functional, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, place_val_zero]

end Algebra

section Transport
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : Med_100 F K} {ι ι' : Type}
  [DecidableEq ι] [DecidableEq ι'] {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} {P' : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι')}
  (ψ : P.L →+* P'.L)

private theorem map_reduction_matrix (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f) :
    (Matrix.of fun j b => exi_110 P' (.inl j) b) =
      ψ.mapMatrix (Matrix.of fun j b => exi_110 P (.inl j) b) := by
  ext j b
  simp [exi_110, hx]

private theorem map_integral_curve (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (a : 𝓑.sta_100) (g : P.L) :
    exists_integral_curve_on_compact P' a (ψ g) = ψ (exists_integral_curve_on_compact P a g) := by
  rw [exists_integral_curve_on_compact, exists_integral_curve_on_compact, finite_derivation_apply, finite_derivation_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, hpd, map_reduction_matrix ψ hx, map_matrix_inverse_entry]

private theorem map_polynomial_transform_1 (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (p : MvPolynomial 𝓑.sta_100 P.L) :
    MvPolynomial.map ψ (standard_monomial_polynomial P p) = standard_monomial_polynomial P' (MvPolynomial.map ψ p) := by
  simp only [standard_monomial_polynomial, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_monomial,
    MvPolynomial.support_map_of_injective _ ψ.injective, MvPolynomial.coeff_map, map_integral_curve ψ hx hpd]

private theorem map_iterated_polynomial_transform (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (m : ℕ)
    (p : MvPolynomial 𝓑.sta_100 P.L) :
    MvPolynomial.map ψ ((standard_monomial_polynomial P)^[m] p) = (standard_monomial_polynomial P')^[m] (MvPolynomial.map ψ p) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, map_polynomial_transform_1 ψ hx hpd]

private theorem map_atlas_transform (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (f : P.L) (m : ℕ) :
    MvPolynomial.map ψ (transform_polynomial_atlas P f m) = transform_polynomial_atlas P' (ψ f) m := by
  rw [transform_polynomial_atlas, transform_polynomial_atlas, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.map_C, map_iterated_polynomial_transform ψ hx hpd, MvPolynomial.map_C, map_inv₀, map_natCast]

private theorem map_local_derivation (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f) (e : ℕ) :
    ψ (exists_local_derivation P e) = exists_local_derivation P' e := by
  simp [exists_local_derivation, map_prod, hx]

private theorem map_standard_monomial (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g)) (e D : ℕ) :
    standard_monomial_polynomial_1 P' e D = MvPolynomial.map ψ (standard_monomial_polynomial_1 P e D) := by
  rw [standard_monomial_polynomial_1, standard_monomial_polynomial_1, sequence_truncation_value, sequence_truncation_value, RingHom.map_det, ← map_local_derivation ψ hx, ← map_local_derivation ψ hx,
    ← map_div₀]
  congr 1
  ext i j
  simp [map_atlas_transform ψ hx hpd]

end Transport

section coprime_plane_polynomial_conditions
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : Med_100 F K} {ι : Type}
  [DecidableEq ι] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) (q : 𝓑.sta_100 → poi_100 F K)

private theorem mem_of_value_ne_zero {O : poi_100 F K} {f : K} (h : value_1 O f ≠ 0) : f ∈ O.1 := by
  by_contra hf
  exact h (by simp [value_1, hf])

private def derivation_embedding_values : Set P.L :=
  {g | ∃ j f, f ∈ (q j).1 ∧ g = P.x (.inl j) f} ∪ Set.range (algebraMap F P.L)

private def coordinate_subring_3 : Subring P.L := Subring.closure (derivation_embedding_values P q)

private def coefficient_subring_2 : Subring P.L :=
  Subring.closure (derivation_embedding_values P q ∪ {((Matrix.of fun j b => exi_110 P (.inl j) b).det)⁻¹, (exists_local_derivation P 0)⁻¹})

variable {P q}

private theorem coordinate_mem_generated_field_1 {j : 𝓑.sta_100} {f : K} (hf : f ∈ (q j).1) :
    P.x (.inl j) f ∈ coordinate_subring_3 P q :=
  Subring.subset_closure (Or.inl ⟨j, f, hf, rfl⟩)

private theorem algebra_map_mem_local_field (c : F) : algebraMap F P.L c ∈ coordinate_subring_3 P q :=
  Subring.subset_closure (Or.inr ⟨c, rfl⟩)

private theorem auxiliary_power_bounds : coordinate_subring_3 P q ≤ coefficient_subring_2 P q :=
  Subring.closure_mono Set.subset_union_left

private theorem coordinate_det_mem (hs : ∀ j b, 𝓑.s b ∈ (q j).1) :
    (Matrix.of fun j b => exi_110 P (.inl j) b).det ∈ coordinate_subring_3 P q :=
  det_mem_subring_3 _ _ fun j b => coordinate_mem_generated_field_1 (hs j b)

private theorem local_derivation_mem (ht : ∀ j, 𝓑.t ∈ (q j).1) (e : ℕ) : exists_local_derivation P e ∈ coordinate_subring_3 P q :=
  prod_mem fun j _ => sub_mem (natCast_mem _ e) (coordinate_mem_generated_field_1 (ht j))

private theorem partial_mem_coordinate_ring (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (j : 𝓑.sta_100) :
    ∀ g ∈ coordinate_subring_3 P q, P.pd (.inl j) g ∈ coordinate_subring_3 P q := by
  refine derivation_mem_closure _ _ ?_
  rintro g (⟨j', f, hf, rfl⟩ | ⟨c, rfl⟩)
  · rw [P.partial_coordinate]
    split_ifs with h
    · obtain rfl := Sum.inl_injective h
      exact coordinate_mem_generated_field_1 (hD j f hf)
    · exact zero_mem _
  · rw [Derivation.map_algebraMap]
    exact zero_mem _

private theorem pderiv_mem (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (j : 𝓑.sta_100) :
    ∀ g ∈ coefficient_subring_2 P q, P.pd (.inl j) g ∈ coefficient_subring_2 P q := by
  have key : ∀ u ∈ coordinate_subring_3 P q, u⁻¹ ∈ coefficient_subring_2 P q → P.pd (.inl j) u⁻¹ ∈ coefficient_subring_2 P q := by
    intro u hu hu'
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu' 2)) (auxiliary_power_bounds (partial_mem_coordinate_ring hD j u hu))
  refine derivation_mem_closure _ _ ?_
  rintro g (hg | hg)
  · exact auxiliary_power_bounds (partial_mem_coordinate_ring hD j g (Subring.subset_closure hg))
  · rcases hg with rfl | rfl
    · exact key _ (coordinate_det_mem hs) (Subring.subset_closure (Or.inr (Or.inl rfl)))
    · exact key _ (local_derivation_mem ht 0) (Subring.subset_closure (Or.inr (Or.inr rfl)))

private theorem inverse_reduction_entry_mem (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (a j : 𝓑.sta_100) :
    (Matrix.of fun j b => exi_110 P (.inl j) b)⁻¹ a j ∈ coefficient_subring_2 P q :=
  inverse_entry_mem_subring _ _ (fun j b => auxiliary_power_bounds (coordinate_mem_generated_field_1 (hs j b)))
    (Subring.subset_closure (Or.inr (Or.inl rfl))) a j

private theorem integral_curve_mem (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (a : 𝓑.sta_100) {g : P.L} (hg : g ∈ coefficient_subring_2 P q) :
    exists_integral_curve_on_compact P a g ∈ coefficient_subring_2 P q := by
  rw [exists_integral_curve_on_compact, finite_derivation_apply]
  exact sum_mem fun j _ => mul_mem (inverse_reduction_entry_mem hs a j) (pderiv_mem hs ht hD j g hg)

private theorem transform_mem_map_range (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) {p : MvPolynomial 𝓑.sta_100 P.L}
    (hp : p ∈ (MvPolynomial.map (coefficient_subring_2 P q).subtype).range) :
    standard_monomial_polynomial P p ∈ (MvPolynomial.map (coefficient_subring_2 P q).subtype).range := by
  have hc := (mem_map_range_iff_coeff_mem _ _).1 hp
  refine sum_mem fun a _ => mul_mem ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩
    (sum_mem fun β _ => ⟨MvPolynomial.monomial β ⟨_, integral_curve_mem hs ht hD a (hc β)⟩, ?_⟩)
  rw [MvPolynomial.map_monomial]
  rfl

private theorem elimination_bound_of_support (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) {g : P.L} (hg : g ∈ coefficient_subring_2 P q) (m : ℕ) :
    transform_polynomial_atlas P g m ∈ (MvPolynomial.map (coefficient_subring_2 P q).subtype).range := by
  have hC : ∀ c (hc : c ∈ coefficient_subring_2 P q),
      MvPolynomial.C c ∈ (MvPolynomial.map (σ := 𝓑.sta_100) (coefficient_subring_2 P q).subtype).range :=
    fun c hc => ⟨MvPolynomial.C ⟨c, hc⟩, MvPolynomial.map_C _ _⟩
  have hfac : ((m.factorial : P.L))⁻¹ ∈ coefficient_subring_2 P q := by
    have h : ((m.factorial : P.L))⁻¹ = algebraMap F P.L ((m.factorial : F))⁻¹ := by
      rw [map_inv₀, map_natCast]
    rw [h]
    exact auxiliary_power_bounds (algebra_map_mem_local_field _)
  rw [transform_polynomial_atlas, MvPolynomial.smul_eq_C_mul]
  have exists_strip_exp_power : ∀ n, (standard_monomial_polynomial P)^[n] (MvPolynomial.C g) ∈
      (MvPolynomial.map (coefficient_subring_2 P q).subtype).range := by
    intro n
    induction n with
    | zero => exact hC g hg
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact transform_mem_map_range hs ht hD ih
  exact mul_mem (hC _ hfac) (exists_strip_exp_power m)

private theorem standard_monomial_mem_map_range (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1)
    (hD : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) (e D : ℕ) :
    standard_monomial_polynomial_1 P e D ∈ (MvPolynomial.map (coefficient_subring_2 P q).subtype).range := by
  have hg : exists_local_derivation P e / exists_local_derivation P 0 ∈ coefficient_subring_2 P q := by
    rw [div_eq_mul_inv]
    exact mul_mem (auxiliary_power_bounds (local_derivation_mem ht e)) (Subring.subset_closure (Or.inr (Or.inr rfl)))
  exact det_mem_subring_3 _ _ fun i j => elimination_bound_of_support hs ht hD hg _

end coprime_plane_polynomial_conditions

section Agree
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : Med_100 F K} {ι ι' : Type}
  [DecidableEq ι] [DecidableEq ι'] {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} {P' : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι')}
  {q : 𝓑.sta_100 → poi_100 F K} {r : ι → poi_100 F K} {r' : ι' → poi_100 F K}
  {z : FieldValuedPoint P.L F} {z' : FieldValuedPoint P'.L F}
  (ψ : P.L →ₐ[F] P'.L)

private theorem local_field_le_equalizer (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hz : CompatiblePointEvaluation P z (Sum.elim q r)) (hz' : CompatiblePointEvaluation P' z' (Sum.elim q r')) :
    coordinate_subring_3 P q ≤ compatible_point_subring z z' ψ.toRingHom := by
  refine Subring.closure_le.2 ?_
  rintro g (⟨j, f, hf, rfl⟩ | ⟨c, rfl⟩)
  · have h1 := hz.mem (.inl j) f hf
    have h2 := hz'.mem (.inl j) f hf
    refine mem_point_equalizer_iff.2 ⟨h1.1, ?_, ?_⟩
    · simpa [hx] using h2.1
    · simpa [hx, h1.2] using h2.2
  · refine mem_point_equalizer_iff.2 ⟨(hz.const c).1, ?_, ?_⟩
    · simpa using (hz'.const c).1
    · simpa [(hz.const c).2] using (hz'.const c).2

private theorem local_subring_le_equalizer (hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f)
    (hz : CompatiblePointEvaluation P z (Sum.elim q r)) (hz' : CompatiblePointEvaluation P' z' (Sum.elim q r')) (hN : Moc_102 𝓑 q)
    (hs : ∀ j b, 𝓑.s b ∈ (q j).1) (ht : ∀ j, 𝓑.t ∈ (q j).1) :
    coefficient_subring_2 P q ≤ compatible_point_subring z z' ψ.toRingHom := by
  have hb := local_field_le_equalizer ψ hx hz hz'
  refine Subring.closure_le.2 ?_
  rintro g (hg | hg)
  · exact hb (Subring.subset_closure hg)
  · rcases hg with rfl | rfl
    · refine inv_mem_compatible_ring hz.inv hz'.inv (hb (coordinate_det_mem hs)) ?_
      rw [det_mem_and_map_1 z (Matrix.of fun j b => exi_110 P (.inl j) b)
        fun j b => (hz.mem (.inl j) _ (hs j b)).1]
      have he : (Matrix.of fun j b => z.val (Matrix.of (fun j b => exi_110 P (.inl j) b) j b)) =
          Matrix.of fun j b => value_1 (q j) (𝓑.s b) := by
        ext j b
        exact (hz.mem (.inl j) _ (hs j b)).2
      rw [he]
      exact hN.2.2
    · refine inv_mem_compatible_ring hz.inv hz'.inv (hb (local_derivation_mem ht 0)) ?_
      have hm : ∀ j, ((0 : ℕ) : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := fun j =>
        z.A.sub_mem (by simp) (hz.mem (.inl j) _ (ht j)).1
      rw [exists_local_derivation, has_value_at_prod z _ hm, Finset.prod_ne_zero_iff]
      intro j _
      rw [Nat.cast_zero, zero_sub, val_flip_signs (hz.mem (.inl j) _ (ht j)).1,
        (hz.mem (.inl j) _ (ht j)).2, neg_ne_zero]
      simpa using hN.2.1 j 0 (Nat.zero_le _)

end Agree

private def sum_empty_embedding (ι M : Type) : ι ⊕ Empty ↪ ι ⊕ M :=
  Function.Embedding.sumMap (Function.Embedding.refl ι) ⟨Empty.elim, fun a => a.elim⟩

public theorem number_field_finite_family_condition_1 : intermediate_field_height_bound_1 := by
  intro F K _ _ _ _ 𝓑 q M _ _ x P z P' z' h_arg_3459 hD hN hs hsx hz hz' e D β
  obtain ⟨ψ, h_loc_18357, h_loc_17946, -⟩ := h_arg_3459 F K 𝓑.D (𝓑.sta_100 ⊕ Empty) (𝓑.sta_100 ⊕ M) P P'
    (sum_empty_embedding 𝓑.sta_100 M)
  have hx : ∀ j f, ψ (P.x (.inl j) f) = P'.x (.inl j) f := fun j f => h_loc_18357 (.inl j) f
  have hpd : ∀ j g, P'.pd (.inl j) (ψ g) = ψ (P.pd (.inl j) g) := fun j g => h_loc_17946 (.inl j) g
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j =>
    mem_of_value_ne_zero (by simpa using hN.2.1 j 0 (Nat.zero_le _))
  have hle := local_subring_le_equalizer ψ hx hz hz' hN hs ht
  obtain ⟨H₀, h_loc_107⟩ := standard_monomial_mem_map_range hs ht hD e D (P := P)
  let h_loc_16503 : coefficient_subring_2 P q →+* z'.A :=
    (ψ.toRingHom.comp (coefficient_subring_2 P q).subtype).codRestrict z'.A
      fun g => (mem_point_equalizer_iff.1 (hle g.2)).2.1
  let w : M → 𝓑.sta_100 → z'.A := fun i a => ⟨exi_110 P' (.inr i) a, (hz'.mem (.inr i) _ (hsx i a)).1⟩
  have hP' : standard_monomial_polynomial_1 P' e D = MvPolynomial.map z'.A.subtype (MvPolynomial.map h_loc_16503 H₀) := by
    rw [map_standard_monomial ψ.toRingHom hx hpd, ← h_loc_107, MvPolynomial.map_map, MvPolynomial.map_map]
    rfl
  have hL : map_of_equiv_add_smul (fun i => exi_110 P' (.inr i)) (standard_monomial_polynomial_1 P' e D) = MvPolynomial.map z'.A.subtype
      (MvPolynomial.eval₂ MvPolynomial.C (fun a => ∑ i, MvPolynomial.C (w i a) * MvPolynomial.X i)
        (MvPolynomial.map h_loc_16503 H₀)) := by
    rw [hP']
    exact map_eval_substitution z'.A.subtype w _
  have hR : map_of_equiv_add_smul (fun i a => value_1 (x i) (𝓑.s a)) (projective_functional z (standard_monomial_polynomial_1 P e D)) =
      MvPolynomial.map z'.φ
      (MvPolynomial.eval₂ MvPolynomial.C (fun a => ∑ i, MvPolynomial.C (w i a) * MvPolynomial.X i)
        (MvPolynomial.map h_loc_16503 H₀)) := by
    rw [← map_eval_substitution z'.φ w, MvPolynomial.map_map]
    congr 1
    · funext i a
      rw [← val_eq_hom]
      exact ((hz'.mem (.inr i) _ (hsx i a)).2).symm
    · ext γ
      rw [coeff_projective_functional, ← h_loc_107, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
        RingHom.comp_apply, ← val_eq_hom]
      exact ((mem_point_equalizer_iff.1 (hle (H₀.coeff γ).2)).2.2).symm
  rw [hL, hR, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  exact ⟨(SetLike.coe_mem _), val_eq_hom _ _⟩

end Corollaries_1.Curves_1
