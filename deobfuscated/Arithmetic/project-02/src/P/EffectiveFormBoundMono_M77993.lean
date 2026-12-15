module
public import P.BoundedLinearNoetherNormalization_M44117

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

namespace bounded_linear_noether_normalization

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, wed_100⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, wed_100⟩

theorem invariant_siegel_family_mono_2 (E : FinitelyIndexedField) {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : g ≤ g') (hw : E.Inv_100 g w) :
    E.Inv_100 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => alg_111 h (hw.2.2 l)⟩

theorem is_integral_of_subalgebra_inclusion_2 {k K : Type} [Field k] [Field K] [Algebra k K] {S T : Subalgebra k K} {x : K}
    (hT : ∀ y ∈ T, IsIntegral S y) (hx : IsIntegral T x) : IsIntegral S x := by
  let M := integralClosure S K
  have h_le_1485 : ∀ y ∈ T, y ∈ M := fun y hy => (mem_integralClosure_iff S K).2 (hT y hy)
  let φ : T →+* M :=
    { toFun := fun y => ⟨y, h_le_1485 y y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra T M := φ.toAlgebra
  have : IsScalarTower T M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact isIntegral_trans (A := M) x (hx.tower_top (A := M))

theorem is_integral_of_mem_subalgebra_3 {k K : Type} [Field k] [Field K] [Algebra k K] {S : Subalgebra k K} {x : K}
    (hx : x ∈ S) : IsIntegral S x :=
  isIntegral_algebraMap (R := S) (x := ⟨x, hx⟩)

theorem exists_invariant_siegel_family (E : FinitelyIndexedField) {γ ι : Type} [Fintype γ] [Fintype ι] {c : γ → E.K} {z : ι → E.K} {g g' : ℕ}
    (hg : g ≤ g') (hz : E.Inv_100 g z) (hi : AlgebraicIndependent (gen c) z) :
    ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.Inv_100 g' (fun k => ∑ i, ℓ k i * z i) ∧
      AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
      ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have complex_function_pairing : (fun k => ∑ i, ((if e k = i then 1 else 0 : ℤ) : E.K) * z i) = z ∘ e := by
    funext k
    simp
  refine ⟨Fintype.card ι, fun k i => if e k = i then 1 else 0, ?_, ?_, ?_⟩
  · rw [complex_function_pairing]
    refine ⟨hz.1.trans hg, ?_, fun k => alg_111 hg (hz.2.2 (e k))⟩
    simpa using hz.2.1.trans hg
  · rw [complex_function_pairing]
    exact hi.comp e e.injective
  · intro i
    rw [complex_function_pairing]
    exact is_integral_of_mem_subalgebra_3 (Algebra.subset_adjoin ⟨e.symm i, by simp⟩)

end bounded_linear_noether_normalization

open bounded_linear_noether_normalization

theorem integral_polynomial_criterion_6 : bounded_linear_noether_normalization := by
  classical
  intro F hF hle E step g γ ι _ _ c z hc hz
  have h_loc_11490 : ∀ n b, b ≤ F^[n] b := fun n b => Function.id_le_iterate_of_id_le hle n b
  suffices key : ∀ (m g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), Fintype.card ι = m → E.Inv_100 g c → E.Inv_100 g z →
      ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.Inv_100 (F^[m] g) (fun k => ∑ i, ℓ k i * z i) ∧
        AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
        ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i) from
    key _ g ι z rfl hc hz
  intro m
  induction m with
  | zero =>
    intro g ι _ z hcard hc hz
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    exact exists_invariant_siegel_family E (h_loc_11490 0 g) hz algebraicIndependent_empty_type
  | succ m ih =>
    intro g ι _ z hcard hc hz
    by_cases hi : AlgebraicIndependent (gen c) z
    · exact exists_invariant_siegel_family E (h_loc_11490 _ g) hz hi
    have eva_108 : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨j⟩ := eva_108
    obtain ⟨n, hn, hj⟩ := step g γ ι c z j hc hz hi
    let z' : {i // i ≠ j} → E.K := fun i => z i - (n i : E.K) * z j
    have h_loc_11165 : Fintype.card {i // i ≠ j} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      simp
    have hc' : E.Inv_100 (F g) c := invariant_siegel_family_mono_2 E (hle g) hc
    have hz' : E.Inv_100 (F g) z' :=
      ⟨hz.1.trans (hle g), (Fintype.card_subtype_le _).trans (hz.2.1.trans (hle g)), fun i => (hn i).2⟩
    obtain ⟨r, galois_coordinate_eq, extended_function_family, hind, hint⟩ := ih (F g) {i // i ≠ j} z' h_loc_11165 hc' hz'
    let ℓ : Fin r → ι → ℤ := fun k i =>
      if h : i = j then -∑ i' : {i // i ≠ j}, galois_coordinate_eq k i' * (n i' : ℤ) else galois_coordinate_eq k ⟨i, h⟩
    have complex_function_pairing : (fun k => ∑ i, (ℓ k i : E.K) * z i) = fun k => ∑ i, (galois_coordinate_eq k i : E.K) * z' i := by
      funext k
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
      simp only [ℓ, z', ↓reduceDIte]
      have : ∀ i : {i // i ≠ j}, (if h : (i : ι) = j then -∑ i' : {i // i ≠ j}, galois_coordinate_eq k i' * (n i' : ℤ)
          else galois_coordinate_eq k ⟨i, h⟩) = galois_coordinate_eq k i := fun i => by simp [i.2]
      simp only [this]
      push_cast
      simp only [mul_sub, Finset.sum_sub_distrib]
      have e : ∑ x : {i // i ≠ j}, (galois_coordinate_eq k x : E.K) * ((n x : E.K) * z j) =
          (∑ x : {i // i ≠ j}, (galois_coordinate_eq k x : E.K) * (n x : E.K)) * z j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]
      ring
    refine ⟨r, ℓ, ?_, ?_, ?_⟩
    · rw [complex_function_pairing, Function.iterate_succ_apply]
      exact extended_function_family
    · rw [complex_function_pairing]
      exact hind
    · rw [complex_function_pairing]
      set A := Algebra.adjoin (gen c) (Set.range fun k => ∑ i, (galois_coordinate_eq k i : E.K) * z' i)
      have h_inj_43 : IsIntegral A (z j) := by
        refine is_integral_of_subalgebra_inclusion_2 (T := Algebra.adjoin (gen c) (Set.range z')) ?_ hj
        intro y hy
        have hle' : Algebra.adjoin (gen c) (Set.range z') ≤ (integralClosure A E.K).restrictScalars (gen c) := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨i, rfl⟩
          exact (mem_integralClosure_iff A E.K).2 (hint i)
        exact (mem_integralClosure_iff A E.K).1 (hle' hy)
      intro i
      by_cases hij : i = j
      · subst hij
        exact h_inj_43
      · have hzi : z i = z' ⟨i, hij⟩ + (n i : E.K) * z j := by simp [z']
        rw [hzi]
        refine (hint ⟨i, hij⟩).add (IsIntegral.mul ?_ h_inj_43)
        simpa using isIntegral_algebraMap (R := A) (A := E.K) (x := (n i : A))

end w_arith.V.EffectiveForm_1.Pol_100
