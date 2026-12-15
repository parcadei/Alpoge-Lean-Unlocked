module
public import P.WeightedNormMulLe_M44174
public import P.ExistsFieldModelOfSaturation_M81298

@[expose] public section

noncomputable section
namespace w_arith.V.SeparatingFormFamily
open Polynomial

namespace witt_splitting_of_separable_reduction

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]

theorem witt_coeff_zero_eval (g : (WittVector p Ω)[X]) (x : WittVector p Ω) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_hom WittVector.constantCoeff x).symm

theorem exists_witt_lift_of_simple_root [CharP Ω p] [PerfectRing Ω p] (g : (WittVector p Ω)[X]) (hg : g.Monic) (a : Ω)
    (ha : (g.map WittVector.constantCoeff).eval a = 0)
    (hd : (derivative (g.map WittVector.constantCoeff)).eval a ≠ 0) :
    ∃ θ : WittVector p Ω, g.eval θ = 0 ∧ θ.coeff 0 = a := by
  have := w_arith.PolynomialIdeals_1.exists_field_model_of_saturation p (k := Ω)
  have := IsAdicComplete.henselianRing (WittVector p Ω) (Ideal.span {(p : WittVector p Ω)})
  have h1 : ∀ z : WittVector p Ω, z ∈ Ideal.span {(p : WittVector p Ω)} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p Ω), w_arith.PolynomialIdeals_1.witt_prime_pow_dvd_iff]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  obtain ⟨θ, hθ, h_loc_1157⟩ := HenselianRing.is_henselian g hg (WittVector.teichmuller p a) (by
      rw [h1, witt_coeff_zero_eval, WittVector.teichmuller_coeff_zero]; exact ha) (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := Ω) _ ?_)
      rw [witt_coeff_zero_eval, WittVector.teichmuller_coeff_zero, ← Polynomial.derivative_map]; exact hd)
  refine ⟨θ, hθ, ?_⟩
  have e : WittVector.constantCoeff (θ - WittVector.teichmuller p a) = 0 := (h1 _).1 h_loc_1157
  rw [map_sub, sub_eq_zero] at e
  exact e.trans (WittVector.teichmuller_coeff_zero p a)

end witt_splitting_of_separable_reduction

theorem polynomial_specialization_bound_holds : witt_splitting_of_separable_reduction := by
  classical
  intro p _ Ω _ _ _ W hW hsep
  set w := W.map WittVector.constantCoeff
  have h_loc_16253 : w.natDegree = W.natDegree := hW.natDegree_map _
  have hcard : w.roots.toFinset.card = W.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      h_loc_16253]
  let e : Fin W.natDegree ≃ w.roots.toFinset := (Finset.equivFinOfCardEq hcard).symm
  have scaled_root_bound : ∀ i, ∃ θ : WittVector p Ω, W.eval θ = 0 ∧ θ.coeff 0 = (e i : Ω) := by
    intro i
    have hm : (e i : Ω) ∈ w.roots := Multiset.mem_toFinset.1 (e i).2
    have ha : w.eval (e i : Ω) = 0 := (Polynomial.mem_roots (hW.map _).ne_zero).1 hm
    refine witt_splitting_of_separable_reduction.exists_witt_lift_of_simple_root W hW _ ha ?_
    have h2 := hsep.aeval_derivative_ne_zero (x := (e i : Ω)) (by rwa [Polynomial.coe_aeval_eq_eval])
    rwa [Polynomial.coe_aeval_eq_eval] at h2
  choose Θ hΘ h_le_3767 using scaled_root_bound
  have hinj : Function.Injective fun i => (Θ i).coeff 0 := by
    intro i j hij
    simp only [h_le_3767] at hij
    exact e.injective (Subtype.ext hij)
  refine ⟨Θ, ?_, hinj⟩
  have h_inj_61 : Function.Injective Θ := fun i j h => hinj (congrArg (fun t => t.coeff 0) h)
  have hle : Finset.univ.val.map Θ ≤ W.roots :=
    (Multiset.le_iff_subset (Multiset.Nodup.map h_inj_61 Finset.univ.nodup)).2 fun t ht => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
      exact (Polynomial.mem_roots hW.ne_zero).2 (hΘ i)
  have heq : Finset.univ.val.map Θ = W.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using Polynomial.card_roots' W)
  have h_loc_2935 : Multiset.card W.roots = W.natDegree := by rw [← heq]; simp
  conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hW h_loc_2935]
  rw [← heq, Multiset.map_map]
  rfl

end w_arith.V.SeparatingFormFamily
