import P.BlockMemLieAlgebraIff_M81612

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B.FiniteRelationWitnesses
open Set Pointwise
variable {G A ι : Type} [Group G] {Λ Γ H : Subgroup G} {T T' : Finset G} {j j' δ m : ℕ}

theorem exists_transversal_card_le_cover (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) : ∃ (Q : Type) (_ : Fintype Q) (o : Q → G), Fintype.card Q ≤ T.card ∧
    (Γ.subgroupOf Λ).index = Fintype.card Q ∧ (∀ q, o q ∈ Λ) ∧ (∀ μ ∈ Λ, ∃ q, (o q)⁻¹ * μ ∈ Γ) ∧ ∀ q q', (o q)⁻¹ * o q' ∈ Γ → q = q' := by
  have k : ∀ q q' : Λ ⧸ Γ.subgroupOf Λ, (q.out.1)⁻¹ * q'.out.1 ∈ Γ → q = q' := fun q q' e =>
    (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (by exact e)).trans (QuotientGroup.out_eq' q'))
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => k q q' (by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rwa [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this)
  let _ := Fintype.ofInjective _ i
  exact ⟨_, inferInstance, fun q : Λ ⧸ Γ.subgroupOf Λ => q.out.1, (Fintype.card_le_of_injective _ i).trans_eq (Fintype.card_coe T),
    Nat.card_eq_fintype_card, fun q => q.out.2, fun μ u => ⟨QuotientGroup.mk ⟨μ, u⟩, (QuotientGroup.eq.1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨μ, u⟩ : Λ ⧸ Γ.subgroupOf Λ)) :)⟩, k⟩
theorem prod_map_permuted_ratio (a : Γ ≤ H) (b : Λ ≤ H) (n : ∀ γ ∈ H, ∀ β ∈ Λ, γ * β * γ⁻¹ ∈ Λ) :
    ∃ P, Γ ≤ P ∧ Λ ≤ P ∧ P ≤ H ∧ ∀ μ ∈ P, ∃ β ∈ Λ, ∃ γ ∈ Γ, μ = β * γ :=
  ⟨⟨⟨⟨{μ | ∃ β ∈ Λ, ∃ γ ∈ Γ, μ = β * γ}, by
      rintro _ _ ⟨β, u, γ, v, rfl⟩ ⟨β', u', γ', v', rfl⟩
      exact ⟨_, mul_mem u (n γ (a v) β' u'), _, mul_mem v v', by group⟩⟩, 1, one_mem _, 1, one_mem _, (one_mul 1).symm⟩, by
      rintro _ ⟨β, u, γ, v, rfl⟩
      exact ⟨_, n _ (a (inv_mem v)) _ (inv_mem u), _, inv_mem v, by group⟩⟩,
    fun γ v => ⟨1, one_mem _, γ, v, (one_mul γ).symm⟩, fun β u => ⟨β, u, 1, one_mem _, (mul_one β).symm⟩, by
      rintro _ ⟨β, u, γ, v, rfl⟩
      exact mul_mem (b u) (a v), fun _ => id⟩
def multiplicity_locus [Fintype ι] (f : ι → Set A) (m : ℕ) : Set A := ⋃ B ∈ (Finset.univ : Finset ι).powersetCard m, ⋂₀ (f '' (B : Set ι))
theorem mem_exact_card_intersection_iff [Fintype ι] {f : ι → Set A} {x : A} : x ∈ multiplicity_locus f m ↔ ∃ B : Finset ι, B.card = m ∧ ∀ i ∈ B, x ∈ f i := by simp [multiplicity_locus]
theorem membership_under_reindexing [Fintype ι] {f : ι → Set A} {x x' : A} (R : ι → ι → Prop) (a : ∀ i, x ∈ f i → ∃ i', R i i' ∧ x' ∈ f i')
    (b : ∀ i₁ i₂ i', R i₁ i' → R i₂ i' → i₁ = i₂) (h : x ∈ multiplicity_locus f m) : x' ∈ multiplicity_locus f m := by
  classical
  obtain ⟨B, rfl, k⟩ := mem_exact_card_intersection_iff.1 h
  choose! φ p q using a
  exact mem_exact_card_intersection_iff.2 ⟨B.image φ, Finset.card_image_of_injOn fun i u i' v e => b _ _ _ (p i (k i u)) (e ▸ p i' (k i' v)),
    Finset.forall_mem_image.2 fun i u => q i (k i u)⟩
variable [MulAction G A] {C C' C₁ S S' S₁ : Set A → Prop} {K K' K₁ : ℕ → Set A → Prop} {V W Y Z y : Set A}
theorem coordinate_closure_mono (l : Γ ≤ Λ) : permuted_coordinate_valuation_gap Γ W ⊆ permuted_coordinate_valuation_gap Λ W := fun _ ⟨γ, a, b⟩ => ⟨γ, l a, b⟩
namespace NoetherianSetSystem
variable (q : NoetherianSetSystem Λ T j C C' S S' K K')
include q
theorem exists_finite_irreducible_cover (s : Finset ι) {f : ι → Set A} (h : ∀ i ∈ s, C (f i)) :
    C (⋃ i ∈ s, f i) ∧ ∀ W, RootCorootAxioms C W → W ⊆ ⋃ i ∈ s, f i → ∃ i ∈ s, W ⊆ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using q.emp, fun W w l => absurd (by simpa using l) w.2.1.ne_empty⟩
  | insert a s _ i =>
    obtain ⟨c, k⟩ := i fun i m => h i (Finset.mem_insert_of_mem m)
    have m := Finset.mem_insert_self a s
    rw [Finset.set_biUnion_insert]
    exact ⟨q.un _ _ (h a m) c, fun W w l => (w.2.2 _ _ (h a m) c l).elim (fun l => ⟨a, m, l⟩) fun l =>
      (k W w l).imp fun _ u => ⟨Finset.mem_insert_of_mem u.1, u.2⟩⟩
theorem exists_root_system_lift (w : RootCorootAxioms C y) (c : RootCorootAxioms C' Y) (l : y ⊆ Y) : ∃ u, RootCorootAxioms C u ∧ y ⊆ u ∧ permuted_coordinate_valuation_gap Λ u = Y := by
  obtain ⟨u, a, rfl⟩ := q.power_series_map_of_derivations c
  obtain ⟨t, m, g⟩ := q.complexity_select_option w a.1 l
  exact ⟨_, q.root_coroot_axioms_smul (q.t t m) a, g, smul_mem_valuation_gap (q.t t m)⟩
theorem trdeg_of_independent_coordinate_polynomials (w : RootCorootAxioms C y) (c : RootCorootAxioms C Y) (e : permuted_coordinate_valuation_gap Λ y = permuted_coordinate_valuation_gap Λ Y) : ∃ t ∈ T, y = t • Y := (q.complexity_select_option w c.1 (subset_valuation_closure.trans_eq e)).imp fun t k =>
  ⟨k.1, k.2.antisymm (q.inj (q.root_coroot_axioms_smul (q.t t k.1) c) w.1 k.2 ((smul_mem_valuation_gap (q.t t k.1)).trans e.symm).subset)⟩
theorem lift (v : C' V) (o : NumberFieldGenerationBounds C' S' V W) : ∃ y, NumberFieldGenerationBounds C S V y ∧ permuted_coordinate_valuation_gap Λ y = W := by
  obtain ⟨y, a, rfl⟩ := q.power_series_map_of_derivations o.1
  exact ⟨y, ⟨a, subset_valuation_closure.trans o.2.1, fun W' b c d => q.defect_eq_dim_sub_of_is_least a ▸ q.defect_eq_dim_sub_of_is_least b ▸ o.2.2 _ (q.sbo b) (q.weight_lt_of_boundary_bound b a.1 c) ((valuation_set_mono d).trans (q.inv v))⟩, rfl⟩
theorem exists_local_analytic_factorization (w : RootCorootAxioms C y) (l : IsLeast {Y | S Y ∧ y ⊆ Y} Z) : IsLeast {Y | S' Y ∧ permuted_coordinate_valuation_gap Λ y ⊆ Y} (permuted_coordinate_valuation_gap Λ Z) :=
  ⟨⟨(q.sp _).2 ⟨_, l.1.1, rfl⟩, valuation_set_mono l.1.2⟩, fun Y ⟨a, b⟩ => by
    obtain ⟨Y₀, c, rfl⟩ := (q.sp _).1 a
    obtain ⟨t, h, g⟩ := q.complexity_select_option w (q.uniform_bound_self_adjoint_integral_matrix c).1 (subset_valuation_closure.trans b)
    exact (valuation_set_mono (l.2 ⟨(q.uniform_bound_self_adjoint_integral_matrix c).2 t (q.t t h), g⟩)).trans_eq (smul_mem_valuation_gap (q.t t h))⟩
theorem finite_intersection_property {f : ι → Set A} (k : ∀ i, K δ (f i)) {B : Finset ι} (n : 0 < B.card) : K δ (⋂₀ (f '' (B : Set ι))) :=
  q.coordinate_evaluation_condition ((Finset.card_pos.1 n).to_set.image _) (by rintro _ ⟨i, -, rfl⟩; exact k i)
theorem opt [Fintype ι] {f : ι → Set A} (k : ∀ i, K δ (f i)) (i₀ : ι) (o : NumberFieldGenerationBounds C S (f i₀) y) (v : ∀ m, permuted_coordinate_valuation_gap Λ (multiplicity_locus f m) ⊆ multiplicity_locus f m) :
    ∃ m, 0 < m ∧ m ≤ Fintype.card ι ∧ NumberFieldGenerationBounds C' S' (multiplicity_locus f m) (permuted_coordinate_valuation_gap Λ y) := by
  classical
  obtain ⟨B₀, b₀⟩ : ∃ B₀ : Finset ι, ∀ i, i ∈ B₀ ↔ y ⊆ f i := ⟨Finset.univ.filter (y ⊆ f ·), by simp⟩
  have n := Finset.card_pos.2 ⟨i₀, (b₀ _).2 o.2.1⟩
  refine ⟨B₀.card, n, B₀.card_le_univ, q.sbo o.1, (valuation_set_mono fun x h => mem_exact_card_intersection_iff.2 ⟨B₀, rfl, fun i m => (b₀ i).1 m h⟩).trans (v _),
    fun Y c d e => ?_⟩
  obtain ⟨u, u1, g, rfl⟩ := q.exists_root_system_lift o.1 c (subset_valuation_closure.trans d.1)
  obtain ⟨B, b, l⟩ := (q.exists_finite_irreducible_cover _ fun B b => q.c.dot_product_ad_eq (q.finite_intersection_property k (n.trans_eq (Finset.mem_powersetCard.1 b).2.symm))).2 _ u1 (subset_valuation_closure.trans e)
  obtain rfl : B = B₀ := Finset.eq_of_subset_of_card_le (fun i h => (b₀ i).2 (g.trans (l.trans (sInter_subset_of_mem ⟨i, h, rfl⟩))))
    (Finset.mem_powersetCard.1 b).2.ge
  rw [q.defect_eq_dim_sub_of_is_least o.1, q.defect_eq_dim_sub_of_is_least u1]
  exact o.2.2 _ u1 ⟨g, fun z => d.2 (valuation_set_mono z)⟩ (l.trans (sInter_subset_of_mem ⟨i₀, (b₀ _).2 o.2.1, rfl⟩))
theorem comp (p : NoetherianSetSystem Γ T' j' C C₁ S S₁ K K₁) (w : RootCorootAxioms C y) (le : Γ ≤ Λ) (z : ∀ Y, C₁ Y → Y ⊆ Z → permuted_coordinate_valuation_gap Λ Y ⊆ Z)
    (h : Maximal (fun Y => RootCorootAxioms C' Y ∧ Y ⊆ Z) (permuted_coordinate_valuation_gap Λ y)) : Maximal (fun Y => RootCorootAxioms C₁ Y ∧ Y ⊆ Z) (permuted_coordinate_valuation_gap Γ y) :=
  ⟨⟨p.sbo w, (coordinate_closure_mono le).trans h.1.2⟩, fun Y c d => by
    obtain ⟨u, u1, g, rfl⟩ := p.exists_root_system_lift w c.1 (subset_valuation_closure.trans d)
    exact valuation_set_mono (q.inj u1 w.1 g (h.2 ⟨q.sbo u1, (valuation_set_mono subset_valuation_closure).trans (z _ c.1.1 c.2)⟩ (valuation_set_mono g)))⟩
theorem lie_102 {𝒪 : Set (Set A)} {U : ℕ → Set A} {c ω : ℕ}
    (a : ∀ W ∈ 𝒪, ∃ y, RootCorootAxioms C y ∧ permuted_coordinate_valuation_gap Γ y = W ∧ ∃ m ∈ Finset.Icc 1 c, NumberFieldGenerationBounds C' S' (U m) (permuted_coordinate_valuation_gap Λ y))
    (h : ∀ m ∈ Finset.Icc 1 c, {W | NumberFieldGenerationBounds C' S' (U m) W}.Finite ∧ {W | NumberFieldGenerationBounds C' S' (U m) W}.ncard ≤ ω) :
    𝒪.Finite ∧ 𝒪.ncard ≤ c * (T.card * ω) := by
  classical
  choose! f f1 f2 using fun W => q.power_series_map_of_derivations (W := W)
  choose! s hs using fun m l => (h m l).1.exists_finset_coe
  have l : 𝒪 ⊆ (Finset.Icc 1 c).biUnion fun m => T.image₂ (fun t W => permuted_coordinate_valuation_gap Γ (t • f W)) (s m) := fun W o => by
    obtain ⟨y, w, rfl, m, b, e⟩ := a W o
    obtain ⟨t, u, g⟩ := q.trdeg_of_independent_coordinate_polynomials w (f1 _ e.1) (f2 _ e.1).symm
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨m, b, Finset.mem_image₂.2 ⟨t, u, _, (hs m b).ge e, congrArg _ g.symm⟩⟩)
  refine ⟨(Finset.finite_toSet _).subset l, ((ncard_le_ncard l).trans_eq (ncard_coe_finset _)).trans
    ((Finset.card_biUnion_le_card_mul _ _ (T.card * ω) fun m b => (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ ?_)).trans_eq
      (by simp))⟩
  rw [← ncard_coe_finset, hs m b]
  exact (h m b).2
end NoetherianSetSystem
end PolynomialMethods.B.FiniteRelationWitnesses
