module
public import P.LiftOfValuationAndNonresonance_M38405

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open scoped NNReal

namespace number_field_point_condition

theorem monomial_family_span {R A ι : Type} [CommRing R] [CommRing A] [Algebra R A] {z : ι → A}
    (hz : AlgebraicIndependent R z) :
    LinearIndependent R fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i := by
  have h := (MvPolynomial.basisMonomials ι R).linearIndependent.map' (MvPolynomial.aeval z).toLinearMap
    (LinearMap.ker_eq_bot.2 hz)
  convert h using 1
  funext d
  simp [MvPolynomial.aeval_monomial, Finsupp.prod]

variable {F : Type} [Field F] [Algebra base_field F]

theorem embedding_of_linear_independence {E : Type} [Field E] [Algebra base_field E] (f : E →ₐ[base_field] F)
    (L' : IntermediateField base_field F)
    (hf : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent base_field x → LinearIndependent L' (f ∘ x))
    (A : Subalgebra base_field F) (hA : ∀ a ∈ A, a ∈ L') {ι : Type} {z : ι → E}
    (hz : AlgebraicIndependent base_field z) : AlgebraicIndependent A (f ∘ z) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  have hmono := monomial_family_span hz
  have hL : LinearIndependent L' (f ∘ fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have := hf s.card ((fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i) ∘ Subtype.val ∘ s.equivFin.symm)
      (hmono.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
    exact (linearIndependent_equiv s.equivFin.symm).1 this
  rw [linearIndependent_iff'] at hL
  have hsum : ∑ d ∈ p.support, (⟨(p.coeff d : F), hA _ (p.coeff d).2⟩ : L') •
      (f ∘ fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i) d = 0 := by
    rw [← hp, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Algebra.smul_def, map_prod, map_pow]
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [MvPolynomial.coeff_zero]
  by_cases hd : d ∈ p.support
  · have h0 := congrArg Subtype.val (hL p.support _ hsum d hd)
    exact Subtype.ext h0
  · exact MvPolynomial.notMem_support_iff.1 hd

end number_field_point_condition

open number_field_point_condition in
public theorem intermediate_field_integrality_30 : core_condition_xi := by
  intro J _ E _ _ F _ _ i g G e φ x hind hadj hx _
  classical
  show Dua_100 base_field (fun n => i (e n).1 (x (e n).1 (e n).2))
  let Y : J × Fin g → F := fun p => i p.1 (x p.1 p.2)
  have h_le_5129 : ∀ (j : J) (p : J × Fin g), p.1 = j → Y p = i j (x j p.2) := by
    rintro j ⟨j', k⟩ h
    dsimp only at h
    subst h
    rfl
  let S : Finset J → Set (J × Fin g) := fun s => {p | p.1 ∈ s}
  have hY : ∀ s : Finset J, AlgebraicIndepOn base_field Y (S s) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · haveI : IsEmpty (S ∅) := ⟨fun p => by simpa [S] using p.2⟩
      exact algebraicIndependent_empty_type
    · intro j s hj ih
      let T := S (insert j s)
      let s' : Set T := {q | (q : J × Fin g).1 ∈ s}
      have h1 : AlgebraicIndependent base_field (fun q : s' => Y q.1.1) :=
        ih.comp (fun q : s' => (⟨q.1.1, q.2⟩ : S s))
          (by
            intro q q' h
            have h' : (q.1.1 : J × Fin g) = q'.1.1 := congrArg (fun r : S s => (r : J × Fin g)) h
            exact Subtype.ext (Subtype.ext h'))
      have hfst : ∀ q : ↥s'ᶜ, (q.1.1 : J × Fin g).1 = j := by
        intro q
        have h1 : (q.1.1 : J × Fin g).1 ∈ insert j s := q.1.2
        have h2 : (q.1.1 : J × Fin g).1 ∉ s := q.2
        rcases Finset.mem_insert.1 h1 with h | h
        · exact h
        · exact absurd h h2
      have hsub : (fun q : T => Y q) '' s' ⊆
          (IntermediateField.adjoin base_field (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j'))).toSubalgebra := by
        rintro _ ⟨q, hq, rfl⟩
        have hq' : (q : J × Fin g).1 ∈ s := hq
        refine IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨(q : J × Fin g).1, ?_, ⟨_, rfl⟩⟩)
        intro h_mem_1544
        rw [h_mem_1544] at hq'
        exact hj hq'
      have hK := embedding_of_linear_independence (i j) _ (hind j) _
        (fun a ha => Algebra.adjoin_le hsub ha) (hx j).1
      have h2 : AlgebraicIndependent (Algebra.adjoin base_field ((fun q : T => Y q) '' s'))
          (fun q : ↥s'ᶜ => Y q.1.1) := by
        have hm : Function.Injective fun q : ↥s'ᶜ => (q.1.1 : J × Fin g).2 := by
          intro q q' h
          exact Subtype.ext (Subtype.ext (Prod.ext ((hfst q).trans (hfst q').symm) h))
        have heq : (fun q : ↥s'ᶜ => Y q.1.1) = (⇑(i j) ∘ x j) ∘ fun q : ↥s'ᶜ => (q.1.1 : J × Fin g).2 :=
          funext fun q => h_le_5129 j _ (hfst q)
        rw [heq]
        exact hK.comp _ hm
      exact (AlgebraicIndependent.iff_adjoin_image s').2 ⟨h1, h2⟩
  have h_loc_1844 : AlgebraicIndependent base_field Y :=
    (hY Finset.univ).comp (fun p => (⟨p, Finset.mem_univ p.1⟩ : S Finset.univ))
      (fun p q h => congrArg Subtype.val h)
  refine ⟨h_loc_1844.comp e e.injective, ?_⟩
  set K0 := IntermediateField.adjoin base_field (Set.range fun n => i (e n).1 (x (e n).1 (e n).2)) with hK0
  have h_loc_2836 : ∀ (j : J) (k : Fin g), i j (x j k) ∈ K0 := fun j k =>
    IntermediateField.subset_adjoin _ _ ⟨e.symm (j, k), by
    show Y (e (e.symm (j, k))) = _
    rw [Equiv.apply_symm_apply]⟩
  have h_loc_2202 : ∀ (j : J) (m : E j), m ∈ IntermediateField.adjoin base_field (Set.range (x j)) → i j m ∈ K0 := by
    intro j m hm
    have hle : IntermediateField.adjoin base_field (Set.range (x j)) ≤ K0.comap (i j) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact h_loc_2836 j k
    exact hle hm
  haveI := fun j => (hx j).2
  let b := fun j => Module.finBasis (IntermediateField.adjoin base_field (Set.range (x j))) (E j)
  let h_loc_6118 : Set F := ⋃ j, Set.range fun k => i j (b j k)
  have hfin : h_loc_6118.Finite := Set.finite_iUnion fun j => Set.finite_range _
  haveI : Finite h_loc_6118 := hfin.to_subtype
  have hint : ∀ z ∈ h_loc_6118, IsIntegral K0 z := by
    intro z hz
    obtain ⟨j, k, rfl⟩ := Set.mem_iUnion.1 hz
    let ρ : IntermediateField.adjoin base_field (Set.range (x j)) →+* K0 :=
      { toFun := fun m => ⟨i j (m : E j), h_loc_2202 j m m.2⟩
        map_one' := Subtype.ext (map_one (i j))
        map_mul' := fun m m' => Subtype.ext (map_mul (i j) (m : E j) m')
        map_zero' := Subtype.ext (map_zero (i j))
        map_add' := fun m m' => Subtype.ext (map_add (i j) (m : E j) m') }
    exact IsIntegral.map_of_comp_eq ρ (i j : E j →+* F) (RingHom.ext fun m => rfl)
      (IsIntegral.of_finite _ (b j k))
  set X := IntermediateField.adjoin K0 h_loc_6118
  haveI hX : FiniteDimensional K0 X := IntermediateField.finiteDimensional_adjoin hint
  have htop : X = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : IntermediateField.adjoin base_field (⋃ j, Set.range (i j)) ≤ X.restrictScalars base_field := by
      rw [IntermediateField.adjoin_le_iff]
      intro z' hz'
      obtain ⟨j, m, rfl⟩ := Set.mem_iUnion.1 hz'
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, ← (b j).sum_repr m, map_sum]
      refine sum_mem fun k _ => ?_
      rw [Algebra.smul_def, map_mul]
      have hb : i j (b j k) ∈ X := IntermediateField.subset_adjoin K0 h_loc_6118 (Set.mem_iUnion.2 ⟨j, k, rfl⟩)
      have hc : i j (algebraMap (IntermediateField.adjoin base_field (Set.range (x j))) (E j) ((b j).repr m k)) ∈ X :=
        IntermediateField.algebraMap_mem X ⟨_, h_loc_2202 j _ ((b j).repr m k).2⟩
      exact mul_mem hc hb
    have hz : z ∈ IntermediateField.adjoin base_field (⋃ j, Set.range (i j)) := by
      rw [hadj]
      exact IntermediateField.mem_top
    exact hle hz
  rw [htop] at hX
  exact (IntermediateField.topEquiv (F := K0) (E := F)).toLinearEquiv.finiteDimensional

end w_arith.AbelianHeights_1.Dual
