module
public import P.WittLiftSubtractionCompatibility_M59692
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonzero_polynomial_principle_of_degree_bound
open MvPolynomial

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : ProjectiveLawRepresentation law V)

def chart_vanishing_ideal_1 (A : Set V) (o : Fin (r + 1)) : Ideal (MvPolynomial (Fin (r + 1)) κ) :=
  ⨅ p : {p : V × (Fin (r + 1) → κ) // p.1 ∈ A ∧ c.Has p.1 p.2 ∧ p.2 o = 1}, RingHom.ker (eval p.1.2)

def coordinate_selection_condition_1 (A : Set V) (o : Fin (r + 1)) {m : ℕ} (i : Fin m → Fin (r + 1)) : Prop :=
  ∀ Q : MvPolynomial (Fin m) κ, (∀ v ∈ A, ∀ x, c.Has v x → x o = 1 → eval (x ∘ i) Q = 0) → Q = 0

def dim (A : Set V) : ℕ :=
  open Classical in Nat.findGreatest (fun m => ∃ (o : Fin (r + 1)) (i : Fin m → Fin (r + 1)), coordinate_selection_condition_1 c A o i) (r + 1)

variable {c}

theorem mem_chart_vanishing_ideal_iff {A : Set V} {o : Fin (r + 1)} {Q : MvPolynomial (Fin (r + 1)) κ} :
    Q ∈ chart_vanishing_ideal_1 c A o ↔ ∀ v ∈ A, ∀ x, c.Has v x → x o = 1 → eval x Q = 0 := by
  simp only [chart_vanishing_ideal_1, Submodule.mem_iInf, RingHom.mem_ker, Subtype.forall, Prod.forall]
  exact ⟨fun h v wed_100 x hx ho => h v x ⟨wed_100, hx, ho⟩, fun h v x ⟨wed_100, hx, ho⟩ => h v wed_100 x hx ho⟩

theorem exists_coordinate_chart_indices {A : Set V} (hA : A.Nonempty) :
    ∃ (o : Fin (r + 1)) (i : Fin (dim c A) → Fin (r + 1)), coordinate_selection_condition_1 c A o i := by
  classical
  obtain ⟨v, wed_100⟩ := hA
  obtain ⟨x, hx⟩ := c.exists_point_of_homogeneous_zero v
  obtain ⟨o, ho⟩ : ∃ o, x o ≠ 0 := by
    by_contra h
    push_neg at h
    exact c.ne_zero hx (funext h)
  have hy : c.Has v ((x o)⁻¹ • x) := (c.base_change_iff_point_condition hx).2 ⟨_, inv_ne_zero ho, rfl⟩
  have hyo : ((x o)⁻¹ • x) o = 1 := by simp [ho]
  have h0 : ∃ (o : Fin (r + 1)) (i : Fin 0 → Fin (r + 1)), coordinate_selection_condition_1 c A o i := by
    refine ⟨o, Fin.elim0, fun Q hQ => ?_⟩
    have h := hQ v wed_100 _ hy hyo
    rw [eq_C_of_isEmpty Q] at h ⊢
    simpa using h
  exact Nat.findGreatest_spec (P := fun m => ∃ (o : Fin (r + 1)) (i : Fin m → Fin (r + 1)), coordinate_selection_condition_1 c A o i)
    (Nat.zero_le _) h0

theorem not_coordinate_chart_condition {A : Set V} {m : ℕ} (hm : dim c A < m) (o : Fin (r + 1)) (i : Fin m → Fin (r + 1)) :
    ¬ coordinate_selection_condition_1 c A o i := by
  classical
  intro hind
  by_cases h_loc_16964 : m ≤ r + 1
  · exact Nat.findGreatest_is_greatest
      (P := fun m => ∃ (o : Fin (r + 1)) (i : Fin m → Fin (r + 1)), coordinate_selection_condition_1 c A o i) hm h_loc_16964 ⟨o, i, hind⟩
  · obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simpa using not_le.1 h_loc_16964)
    have h := hind (X a - X b) fun v _ x _ _ => by simp [heq]
    exact hab (X_injective (sub_eq_zero.1 h))

namespace exists_image_submodule_same_finrank

lemma aeval_quotient_rename {N m : ℕ} (P : Ideal (MvPolynomial (Fin N) κ)) (j : Fin m → Fin N)
    (Q : MvPolynomial (Fin m) κ) :
    aeval ((fun k => Ideal.Quotient.mk P (X k)) ∘ j) Q = Ideal.Quotient.mk P (rename j Q) := by
  rw [← aeval_rename]
  show _ = Ideal.Quotient.mkₐ κ P (rename j Q)
  conv_rhs => rw [aeval_unique (Ideal.Quotient.mkₐ κ P)]
  rfl

lemma adjoin_quotient_variables_eq_top_1 {N : ℕ} (P : Ideal (MvPolynomial (Fin N) κ)) :
    Algebra.adjoin κ (Set.range fun k => Ideal.Quotient.mk P (X k)) = ⊤ := by
  have : (Set.range fun k => Ideal.Quotient.mk P (X k)) = Ideal.Quotient.mkₐ κ P '' Set.range X := by
    rw [← Set.range_comp]; rfl
  rw [this, ← AlgHom.map_adjoin, adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
  exact Ideal.Quotient.mkₐ_surjective κ P

lemma exists_siegel_vector {B : Type} [CommRing B] [IsDomain B] [Algebra κ B] {N : ℕ} (g : Fin N → B)
    (hg : Algebra.adjoin κ (Set.range g) = ⊤) {m : ℕ} (hm : (m : Cardinal) ≤ Algebra.trdeg κ B) :
    ∃ j : Fin m → Fin N, AlgebraicIndependent κ (g ∘ j) := by
  have : FaithfulSMul κ B := (faithfulSMul_iff_algebraMap_injective κ B).2 (algebraMap κ B).injective
  have : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range g)) B := ⟨fun b => by
    have hb : b ∈ Algebra.adjoin κ (Set.range g) := by rw [hg]; exact Algebra.mem_top
    exact isAlgebraic_algebraMap (R := Algebra.adjoin κ (Set.range g)) (⟨b, hb⟩ : Algebra.adjoin κ (Set.range g))⟩
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := exists_isTranscendenceBasis_subset (R := κ) (Set.range g)
  rw [← ht.cardinalMk_eq_trdeg, ← Cardinal.mk_fin, Cardinal.le_def] at hm
  obtain ⟨e⟩ := hm
  choose f hf using fun b : t => polynomial_criterion_of_level_bounds b.2
  refine ⟨f ∘ e, ?_⟩
  have : g ∘ f ∘ e = ((↑) : t → B) ∘ e := funext fun a => hf (e a)
  rw [this]
  exact ht.1.comp e e.injective

lemma prime_eq_of_trdeg_bound {N d : ℕ} {P₀ P : Ideal (MvPolynomial (Fin N) κ)} [P₀.IsPrime] [P.IsPrime]
    (hle : P₀ ≤ P) (hP : (d : Cardinal) ≤ Algebra.trdeg κ (MvPolynomial (Fin N) κ ⧸ P))
    (hP₀ : Algebra.trdeg κ (MvPolynomial (Fin N) κ ⧸ P₀) ≤ d) : P₀ = P := by
  obtain ⟨j, hj⟩ := exists_siegel_vector _ (adjoin_quotient_variables_eq_top_1 P) hP
  obtain ⟨φ, h_loc_22889⟩ : ∃ φ : (MvPolynomial (Fin N) κ ⧸ P₀) →ₐ[κ] (MvPolynomial (Fin N) κ ⧸ P),
      ∀ p, φ (Ideal.Quotient.mk P₀ p) = Ideal.Quotient.mk P p :=
    ⟨Ideal.Quotient.factorₐ κ hle, fun _ => rfl⟩
  have hφ : ∀ Q : MvPolynomial (Fin d) κ, φ (aeval ((fun k => Ideal.Quotient.mk P₀ (X k)) ∘ j) Q) =
      aeval ((fun k => Ideal.Quotient.mk P (X k)) ∘ j) Q := by
    intro Q
    rw [aeval_quotient_rename, aeval_quotient_rename, h_loc_22889]
  have degree_budget : AlgebraicIndependent κ ((fun k => Ideal.Quotient.mk P₀ (X k)) ∘ j) := by
    intro Q₁ Q₂ h
    apply hj
    rw [← hφ, ← hφ, h]
  by_contra eva_108
  obtain ⟨f, hfP, h_arg_12126⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle eva_108)
  have hb₀ : Ideal.Quotient.mk P₀ f ≠ 0 := fun h => h_arg_12126 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have exists_det_difference_representation : Ideal.Quotient.mk P₀ f ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, h_loc_22889, Ideal.Quotient.eq_zero_iff_mem]
    exact hfP
  have halg : IsAlgebraic (Algebra.adjoin κ (Set.range ((fun k => Ideal.Quotient.mk P₀ (X k)) ∘ j)))
      (Ideal.Quotient.mk P₀ f) := by
    by_contra ht
    have h := ((degree_budget.option_iff_transcendental _).2 ht).cardinalMk_le_trdeg.trans hP₀
    rw [Cardinal.mk_option, Cardinal.mk_fin] at h
    exact absurd (by exact_mod_cast h : d + 1 ≤ d) (Nat.not_succ_le_self d)
  obtain ⟨s, hs, hs₀⟩ := (Submodule.ne_bot_iff _).1 (Ideal.under_ne_bot_of_algebraic_mem hb₀ exists_det_difference_representation halg)
  have hs' : φ (s : MvPolynomial (Fin N) κ ⧸ P₀) = 0 := RingHom.mem_ker.1 (Ideal.mem_comap.1 hs)
  have hsr : (s : MvPolynomial (Fin N) κ ⧸ P₀) ∈ (aeval (R := κ) ((fun k => Ideal.Quotient.mk P₀ (X k)) ∘ j)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact s.2
  obtain ⟨G, hG⟩ := (AlgHom.mem_range _).1 hsr
  have hG₀ : G = 0 := hj (by rw [map_zero, ← hφ, hG]; exact hs')
  exact hs₀ (Subtype.ext (by simp [← hG, hG₀]))

end exists_image_submodule_same_finrank

open exists_image_submodule_same_finrank in
theorem trdeg_le_dimension_of_vanishing {A : Set V} {o : Fin (r + 1)} (P : Ideal (MvPolynomial (Fin (r + 1)) κ)) [P.IsPrime]
    (hP : chart_vanishing_ideal_1 c A o ≤ P) : Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ P) ≤ dim c A := by
  by_contra h
  push_neg at h
  have h₁ : ((dim c A + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ P) := by
    rw [Nat.cast_succ]
    exact (Cardinal.add_one_le_succ _).trans (Order.succ_le_of_lt h)
  obtain ⟨j, hj⟩ := exists_siegel_vector _ (adjoin_quotient_variables_eq_top_1 P) h₁
  refine not_coordinate_chart_condition (c := c) (A := A) (lt_add_one (dim c A)) o j fun Q hQ => hj ?_
  rw [map_zero, aeval_quotient_rename, Ideal.Quotient.eq_zero_iff_mem]
  exact hP (mem_chart_vanishing_ideal_iff.2 fun v wed_100 x hx ho => by rw [eval_rename]; exact hQ v wed_100 x hx ho)

variable (c) in
theorem finite_primes_of_trdeg_bound (A : Set V) (o : Fin (r + 1)) :
    {P : Ideal (MvPolynomial (Fin (r + 1)) κ) | P.IsPrime ∧ chart_vanishing_ideal_1 c A o ≤ P ∧
      (dim c A : Cardinal) ≤ Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ P)}.Finite := by
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (chart_vanishing_ideal_1 c A o)).subset ?_
  rintro P ⟨hP, hle, hdim⟩
  obtain ⟨P₀, hP₀, h_arg_4976⟩ := Ideal.exists_minimalPrimes_le hle
  have : P₀.IsPrime := hP₀.1.1
  rwa [← exists_image_submodule_same_finrank.prime_eq_of_trdeg_bound h_arg_4976 hdim (trdeg_le_dimension_of_vanishing P₀ hP₀.1.2)]

end Corollaries_1.LogCotangent_1.nonzero_polynomial_principle_of_degree_bound
