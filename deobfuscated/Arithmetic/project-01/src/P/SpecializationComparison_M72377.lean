import P.ExistsUniformTraceBound_M06476
import P.ExistsSubquotientOrderHom_M74613
import P.ExistsComplexAutExtension_M75231
import P.PrimeQuotientSubstitutionRelations_M39144

namespace DualLieFrames.T

open CategoryTheory AlgebraicGeometry Matrix int_106
variable {p : Fin 6 → ℂ × ℂ} {M : Equ_100} {e : Alg_100 →+* ℂ} {B : Abe_100 M} {σ τ : RingAut ℂ}

theorem specialization_comparison (e : Alg_100 →+* ℂ) (g : RingAut Alg_100) : ∃ σ : RingAut ℂ, ∀ z, σ (e z) = e (g z) := by
  exact exists_complex_aut_extension e g

theorem countable_algebraic_numbers_1 : Countable Alg_100 := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Alg_100).mono
  fun x _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)

theorem exists_finite_galois_separator {ι : Type} [Countable ι] (S₀ : Finset Alg_100) (C : ι → Set (compatible_group_actions M))
    (h₁ : ∀ g : compatible_group_actions M, (∀ z ∈ S₀, g.1 z = z) → ∃ i, g ∈ C i)
    (h₂ : ∀ i (g : compatible_group_actions M), (∀ z ∈ S₀, g.1 z = z) → g ∉ C i → ∃ S : Finset Alg_100, ∀ g' : compatible_group_actions M,
      (∀ z ∈ S₀, g'.1 z = z) → (∀ z ∈ S, g'.1 z = g.1 z) → g' ∉ C i) :
    ∃ (i : ι) (g₀ : compatible_group_actions M) (S : Finset Alg_100), (∀ z ∈ S₀, g₀.1 z = z) ∧ ∀ g : compatible_group_actions M,
      (∀ z ∈ S₀, g.1 z = z) → (∀ z ∈ S, g.1 z = g₀.1 z) → g ∈ C i := by
  classical
  have := countable_algebraic_numbers_1
  obtain ⟨i₀, -⟩ := h₁ 1 fun _ _ => rfl
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨z, hz⟩ := exists_surjective_nat (ι × Alg_100)
  by_contra! H
  have st : ∀ (n : ℕ) (x : {g : compatible_group_actions M // ∀ z ∈ S₀, g.1 z = z} × Finset Alg_100),
      ∃ y : {g : compatible_group_actions M // ∀ z ∈ S₀, g.1 z = z} × Finset Alg_100, x.2 ⊆ y.2 ∧ (z n).2 ∈ y.2 ∧
        (∀ a ∈ x.2, y.1.1.1 a = x.1.1.1 a) ∧ ∀ g : compatible_group_actions M, (∀ z ∈ S₀, g.1 z = z) →
          (∀ a ∈ y.2, g.1 a = y.1.1.1 a) → g ∉ C (z n).1 := fun n x => by
    obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := H (z n).1 x.1.1 x.2 x.1.2
    obtain ⟨S, hS⟩ := h₂ _ g g1 lift_compatibility_of_intertwining
    exact ⟨(⟨g, g1⟩, insert (z n).2 (x.2 ∪ S)), fun a ha => by simp [ha], by simp, g2,
      fun g' a b => hS g' a fun c hc => b c (by simp [hc])⟩
  choose F f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine using st
  let x : ℕ → {g : compatible_group_actions M // ∀ z ∈ S₀, g.1 z = z} × Finset Alg_100 :=
    Nat.rec (⟨1, fun _ _ => rfl⟩, ∅) F
  have mono : ∀ n, ∀ a ∈ (x n).2, ∀ m, n ≤ m → a ∈ (x m).2 ∧ (x m).1.1.1 a = (x n).1.1.1 a :=
    fun n a ha m l => by
      induction l with
      | refl => exact ⟨ha, rfl⟩
      | step _ ih => exact ⟨f1 _ _ ih.1, (map_ring_bifiltration_exp_mul_exp _ _ a ih.1).trans ih.2⟩
  choose G hG using fun a : Alg_100 => show ∃ b, ∀ᶠ m in Filter.atTop, (x m).1.1.1 a = b by
    obtain ⟨n, hn⟩ := hz (i₀, a)
    exact ⟨_, Filter.eventually_atTop.2 ⟨n + 1, fun m l =>
      (mono (n + 1) a (by simpa [hn] using f2 n (x n)) m l).2⟩⟩
  have exi_200 : ∀ a b c, ∃ g : RingAut Alg_100, G a = g a ∧ G b = g b ∧ G c = g c := fun a b c =>
    ((hG a).and ((hG b).and (hG c))).exists.elim fun m k => ⟨_, k.1.symm, k.2.1.symm, k.2.2.symm⟩
  let r : Alg_100 →+* Alg_100 := ⟨⟨⟨G, (exi_200 1 1 1).elim fun g k => k.1.trans (map_one g)⟩, fun a b =>
    (exi_200 a b (a * b)).elim fun g k => by simp only [k, map_mul]⟩,
    (exi_200 0 0 0).elim fun g k => k.1.trans (map_zero g), fun a b =>
    (exi_200 a b (a + b)).elim fun g k => by simp only [k, map_add]⟩
  let g : compatible_group_actions M := ⟨RingEquiv.ofBijective r
    ((AlgebraicClosure.isAlgebraic ℚ).algHom_bijective r.toRatAlgHom), fun a ha =>
      (hG a).exists.elim fun m k => k.symm.trans ((x m).1.1.2 a ha)⟩
  have symmetric_shear_conjugation : ∀ a ∈ S₀, g.1 a = a := fun a ha =>
    (hG a).exists.elim fun m k => k.symm.trans ((x m).1.2 a ha)
  obtain ⟨i, hi⟩ := h₁ g symmetric_shear_conjugation
  obtain ⟨n, hn⟩ := hz (i, 0)
  refine lie_bracket_matrix_intertwine n (x n) g symmetric_shear_conjugation (fun a ha => ?_) (hn ▸ hi)
  obtain ⟨m, k, l⟩ := ((hG a).and (Filter.eventually_ge_atTop (n + 1))).exists
  exact k.symm.trans (mono (n + 1) a ha m l).2

end DualLieFrames.T
