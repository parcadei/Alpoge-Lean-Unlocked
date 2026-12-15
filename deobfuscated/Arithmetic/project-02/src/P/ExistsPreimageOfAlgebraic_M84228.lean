import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Int.Star
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Invariant.Profinite
import P.MemRangeOfIsAlgebraic_M16497

section

namespace ExplicitBounds_1.torsion_conjecture

open Matrix

theorem finite_action_lift {A G Γ : Type} [AddCommGroup A] [AddCommGroup G] [Group Γ]
    {L : AddSubgroup A}
    (π : A →+ G) (hk : π.ker ≤ L) (α : Γ → G →+ G) (h1 : ∀ y, α 1 y = y)
    (hm : ∀ g g' y, α (g * g') y = α g (α g' y))
    (ex : ∀ g a, ∃ a', α g (π a) = π a' ∧ (a ∈ L → a' ∈ L)) :
    ∃ Φ : Γ →* AddMonoid.End (A ⧸ L), ∀ g (a a' : A), α g (π a) = π a' → Φ g a = a' := by
  choose r r1 r2 using ex
  have k : ∀ {a a' : A}, π a = π a' → (a : A ⧸ L) = a' := fun e =>
    QuotientAddGroup.eq_iff_sub_mem.2 (hk (by rw [AddMonoidHom.mem_ker, map_sub, e, sub_self]))
  let φ : Γ → AddMonoid.End (A ⧸ L) := fun g => QuotientAddGroup.lift L
    (AddMonoidHom.mk' (fun a => (r g a : A ⧸ L)) fun a b =>
      k (by rw [map_add, ← r1, ← r1, ← r1, map_add, map_add]))
    fun a ha => (QuotientAddGroup.eq_zero_iff _).2 (r2 g a ha)
  have e : ∀ g (a a' : A), α g (π a) = π a' → φ g a = a' :=
    fun g a a' h => k ((r1 g a).symm.trans h)
  refine ⟨⟨⟨φ, AddMonoidHom.ext fun y => ?_⟩, fun g g' => AddMonoidHom.ext fun y => ?_⟩, e⟩ <;>
    induction y using QuotientAddGroup.induction_on with | H a => ?_
  · exact e 1 a a (h1 _)
  · exact (e _ a _ (by rw [hm, r1, r1])).trans (e g _ _ (r1 g _)).symm

end ExplicitBounds_1.torsion_conjecture

namespace ExplicitBounds_1.torsion_conjecture

open Matrix MvPolynomial
section

theorem exists_coprime_mul_pow_divisible {r : ℕ} (A : ℕ) (hA : A ≠ 0) :
    ∃ k c, c.Coprime r ∧ A ∣ c * r ^ k := by
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    by_cases h : A.Coprime r
    · exact ⟨0, A, h, by simp⟩
    obtain ⟨B, hB⟩ := Nat.gcd_dvd_left A r
    have constantZero_1 : B ≠ 0 := by rintro rfl; exact hA hB
    have : 1 < A.gcd r := lt_of_le_of_ne (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hA))
      (Ne.symm h)
    obtain ⟨k, c, h₁, h₂⟩ := ih B (by nlinarith [Nat.pos_of_ne_zero constantZero_1]) constantZero_1
    refine ⟨k + 1, c, h₁, ?_⟩
    rw [hB, pow_succ, ← mul_assoc, mul_comm (A.gcd r)]
    exact mul_dvd_mul h₂ (Nat.gcd_dvd_right A r)

end

end ExplicitBounds_1.torsion_conjecture

end

section

section
open ExplicitBounds_1.AbelianVariety_1
namespace ExplicitBounds_1.torsion_conjecture

open CategoryTheory AlgebraicGeometry Matrix
variable {p : Fin 6 → ℂ × ℂ} {M : padic_galois_group} {e : rational_alg_closure →+* ℂ} {B : ProperIntegralVariety M}
    {σ τ : RingAut ℂ}
variable {w : B.X ⟶ B.X}

theorem exists_induced_field_map (e : rational_alg_closure →+* ℂ) {K : padic_galois_group} {σ : RingAut ℂ}
    (hσ : ∀ x ∈ K, σ (e x) = e x) :
    ∃ g : number_field_extension_data_1 K, ∀ x, σ (e x) = e (g.1 x) := by
  have : IsAlgClosure ℚ rational_alg_closure := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ rational_alg_closure := IsAlgClosure.isGalois ℚ rational_alg_closure
  let _ : Algebra rational_alg_closure ℂ := e.toAlgebra
  have : IsScalarTower ℚ rational_alg_closure ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ψ : rational_alg_closure →ₐ[ℚ] ℂ := (σ.toRingHom.comp e).toRatAlgHom
  have k : ∀ x, σ (e x) = e (ψ.restrictNormal' rational_alg_closure x) := fun x =>
    (ψ.restrictNormal_commutes rational_alg_closure x).symm
  exact ⟨⟨(ψ.restrictNormal' rational_alg_closure).toRingEquiv, fun x hx =>
    e.injective ((k x).symm.trans (hσ x hx))⟩, k⟩

theorem aut_comp_base_embedding (hσ : ∀ z ∈ M, σ (e z) = e z) :
    (σ : ℂ →+* ℂ).comp (e.comp (algebraMap M rational_alg_closure)) = e.comp (algebraMap M rational_alg_closure) :=
  RingHom.ext fun z => hσ z z.2

end ExplicitBounds_1.torsion_conjecture

end

namespace ExplicitBounds_1.torsion_conjecture

open NumberField IntermediateField
section
variable (k : Type) [Field k] [NumberField k] [Algebra k rational_alg_closure]

theorem rational_algebraic_closure_galois : IsGalois k rational_alg_closure := by
  have : Algebra.IsAlgebraic ℚ rational_alg_closure := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure k rational_alg_closure := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  exact IsAlgClosure.isGalois k rational_alg_closure

instance : SMulCommClass (rational_alg_closure ≃ₐ[k] rational_alg_closure) (𝓞 k) (𝓞 rational_alg_closure) :=
  ⟨fun g a x => RingOfIntegers.ext (by
  rw [Algebra.smul_def, Algebra.smul_def]
  change g (algebraMap k rational_alg_closure a * x) = algebraMap k rational_alg_closure a * g x
  rw [map_mul, g.commutes])⟩

theorem galois_action_on_integers_1 :
    Algebra.IsInvariant (𝓞 k) (𝓞 rational_alg_closure) (rational_alg_closure ≃ₐ[k] rational_alg_closure) := ⟨fun x hx => by
  have := rational_algebraic_closure_galois k
  have h1 : (x : rational_alg_closure) ∈ (⊥ : IntermediateField k rational_alg_closure) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, mem_fixedField_iff]
    exact fun g _ => congrArg Subtype.val (hx g)
  obtain ⟨q, hq⟩ := mem_bot.1 h1
  have h2 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (algebraMap k rational_alg_closure).toIntAlgHom
      (algebraMap k rational_alg_closure).injective).1
      (hq ▸ x.isIntegral_coe : IsIntegral ℤ (algebraMap k rational_alg_closure q))
  exact ⟨⟨q, h2⟩, RingOfIntegers.ext hq⟩⟩

theorem exists_automorphism_transporting_primes (P Q : Ideal (𝓞 rational_alg_closure)) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) :
    ∃ g : rational_alg_closure ≃ₐ[k] rational_alg_closure, ∀ x : 𝓞 rational_alg_closure, x ∈ Q ↔ g • x ∈ P := by
  have := rational_algebraic_closure_galois k
  have := galois_action_on_integers_1 k
  let _ : TopologicalSpace (𝓞 rational_alg_closure) := ⊥
  have : DiscreteTopology (𝓞 rational_alg_closure) := ⟨rfl⟩
  have : ContinuousSMul (rational_alg_closure ≃ₐ[k] rational_alg_closure) (𝓞 rational_alg_closure) :=
    continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := k) (x : rational_alg_closure) using 2
    ext g
    exact RingOfIntegers.ext_iff
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := rational_alg_closure ≃ₐ[k] rational_alg_closure) P Q h
  exact ⟨g⁻¹, fun x => by rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]⟩

end

end ExplicitBounds_1.torsion_conjecture

section
open ExplicitBounds_1.AbelianVariety_1
namespace ExplicitBounds_1.torsion_conjecture

open CategoryTheory AlgebraicGeometry Matrix
variable {p : Fin 6 → ℂ × ℂ} {M : padic_galois_group} {e : rational_alg_closure →+* ℂ} {B : ProperIntegralVariety M}
    {σ τ : RingAut ℂ}

theorem exists_complex_automorphism_extending_2 (e : rational_alg_closure →+* ℂ) (g : RingAut rational_alg_closure) :
    ∃ σ : RingAut ℂ, ∀ z, σ (e z) = e (g z) := by
  exact exists_complex_automorphism_extending_1 e g

theorem countable_rational_alg_closure : Countable rational_alg_closure :=
  Set.countable_univ_iff.1 ((Algebraic.countable ℚ rational_alg_closure).mono
  fun x _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)

theorem exists_finite_fixing_set_3 {ι : Type} [Countable ι] (S₀ : Finset rational_alg_closure)
    (C : ι → Set (number_field_extension_data_1 M))
    (h₁ : ∀ g : number_field_extension_data_1 M, (∀ z ∈ S₀, g.1 z = z) → ∃ i, g ∈ C i)
    (h₂ : ∀ i (g : number_field_extension_data_1 M), (∀ z ∈ S₀, g.1 z = z) → g ∉ C i → ∃ S : Finset rational_alg_closure,
      ∀ g' : number_field_extension_data_1 M,
      (∀ z ∈ S₀, g'.1 z = z) → (∀ z ∈ S, g'.1 z = g.1 z) → g' ∉ C i) :
    ∃ (i : ι) (g₀ : number_field_extension_data_1 M) (S : Finset rational_alg_closure), (∀ z ∈ S₀, g₀.1 z = z) ∧
      ∀ g : number_field_extension_data_1 M,
      (∀ z ∈ S₀, g.1 z = z) → (∀ z ∈ S, g.1 z = g₀.1 z) → g ∈ C i := by
  classical
  have := countable_rational_alg_closure
  obtain ⟨i₀, -⟩ := h₁ 1 fun _ _ => rfl
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨z, hz⟩ := exists_surjective_nat (ι × rational_alg_closure)
  by_contra! H
  have st : ∀ (n : ℕ) (x : {g : number_field_extension_data_1 M // ∀ z ∈ S₀, g.1 z = z} × Finset rational_alg_closure),
      ∃ y : {g : number_field_extension_data_1 M // ∀ z ∈ S₀, g.1 z = z} × Finset rational_alg_closure, x.2 ⊆ y.2 ∧
        (z n).2 ∈ y.2 ∧
        (∀ a ∈ x.2, y.1.1.1 a = x.1.1.1 a) ∧ ∀ g : number_field_extension_data_1 M, (∀ z ∈ S₀, g.1 z = z) →
          (∀ a ∈ y.2, g.1 a = y.1.1.1 a) → g ∉ C (z n).1 := fun n x => by
    obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := H (z n).1 x.1.1 x.2 x.1.2
    obtain ⟨S, hS⟩ := h₂ _ g g1 lift_compatibility_of_intertwining
    exact ⟨(⟨g, g1⟩, insert (z n).2 (x.2 ∪ S)), fun a ha => by simp [ha], by simp, g2,
      fun g' a b => hS g' a fun c hc => b c (by simp [hc])⟩
  choose F f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine using st
  let x : ℕ → {g : number_field_extension_data_1 M // ∀ z ∈ S₀, g.1 z = z} × Finset rational_alg_closure :=
    Nat.rec (⟨1, fun _ _ => rfl⟩, ∅) F
  have mono : ∀ n, ∀ a ∈ (x n).2, ∀ m, n ≤ m → a ∈ (x m).2 ∧ (x m).1.1.1 a = (x n).1.1.1 a :=
    fun n a ha m l => by
      induction l with
      | refl => exact ⟨ha, rfl⟩
      | step _ ih => exact ⟨f1 _ _ ih.1, (map_ring_bifiltration_exp_mul_exp _ _ a ih.1).trans ih.2⟩
  choose G hG using fun a : rational_alg_closure => show ∃ b, ∀ᶠ m in Filter.atTop, (x m).1.1.1 a = b by
    obtain ⟨n, hn⟩ := hz (i₀, a)
    exact ⟨_, Filter.eventually_atTop.2 ⟨n + 1, fun m l =>
      (mono (n + 1) a (by simpa [hn] using f2 n (x n)) m l).2⟩⟩
  have exi_200 : ∀ a b c, ∃ g : RingAut rational_alg_closure, G a = g a ∧ G b = g b ∧ G c = g c := fun a b c =>
    ((hG a).and ((hG b).and (hG c))).exists.elim fun m k => ⟨_, k.1.symm, k.2.1.symm, k.2.2.symm⟩
  let r : rational_alg_closure →+* rational_alg_closure :=
    ⟨⟨⟨G, (exi_200 1 1 1).elim fun g k => k.1.trans (map_one g)⟩, fun a b =>
    (exi_200 a b (a * b)).elim fun g k => by simp only [k, map_mul]⟩,
    (exi_200 0 0 0).elim fun g k => k.1.trans (map_zero g), fun a b =>
    (exi_200 a b (a + b)).elim fun g k => by simp only [k, map_add]⟩
  let g : number_field_extension_data_1 M := ⟨RingEquiv.ofBijective r
    ((AlgebraicClosure.isAlgebraic ℚ).algHom_bijective r.toRatAlgHom), fun a ha =>
      (hG a).exists.elim fun m k => k.symm.trans ((x m).1.1.2 a ha)⟩
  have symmetric_shear_conjugation : ∀ a ∈ S₀, g.1 a = a := fun a ha =>
    (hG a).exists.elim fun m k => k.symm.trans ((x m).1.2 a ha)
  obtain ⟨i, hi⟩ := h₁ g symmetric_shear_conjugation
  obtain ⟨n, hn⟩ := hz (i, 0)
  refine lie_bracket_matrix_intertwine n (x n) g symmetric_shear_conjugation (fun a ha => ?_) (hn ▸ hi)
  obtain ⟨m, k, l⟩ := ((hG a).and (Filter.eventually_ge_atTop (n + 1))).exists
  exact k.symm.trans (mono (n + 1) a ha m l).2

end ExplicitBounds_1.torsion_conjecture

end

namespace ExplicitBounds_1.torsion_conjecture

open Complex ComplexConjugate

variable {κ N : ℕ}
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)] {φ : ∀ j, ℂ → d j → ℂ}
section

theorem exists_preimage_of_is_algebraic_1 (ι : rational_alg_closure →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) :
    ∃ y, ι y = x := by
  obtain ⟨p, p0, hp⟩ := h
  refine (IsAlgClosed.splits (p.map (algebraMap ℚ rational_alg_closure))).mem_range_of_isRoot
    (Polynomial.map_ne_zero p0) ?_
  rwa [Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℚ ℂ), Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap]

end

end ExplicitBounds_1.torsion_conjecture

namespace ExplicitBounds_1.torsion_conjecture

open Complex ComplexConjugate

theorem exists_preimage_of_algebraic_1 (e : rational_alg_closure →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) :
    ∃ y, e y = x := by
  let _ : Algebra rational_alg_closure ℂ := e.toAlgebra
  have : IsScalarTower ℚ rational_alg_closure ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h1 : IsIntegral rational_alg_closure x := (h.tower_top rational_alg_closure).isIntegral
  exact minpoly.mem_range_of_degree_eq_one rational_alg_closure x
    (IsAlgClosed.degree_eq_one_of_irreducible rational_alg_closure (minpoly.irreducible h1))

end ExplicitBounds_1.torsion_conjecture

namespace ExplicitBounds_1.torsion_conjecture

variable {p : ℕ} [Fact p.Prime] {Ω Ω' : Type} [Field Ω] [Field Ω'] {e : rational_alg_closure →+* Ω}
variable [IsAlgClosed Ω]

private theorem exists_aut_preserving_polynomial_eval [Algebra rational_alg_closure Ω] {s : Set Ω}
    (hs : IsTranscendenceBasis rational_alg_closure ((↑) : s → Ω))
    (τ : MvPolynomial s rational_alg_closure ≃+* MvPolynomial s rational_alg_closure) : ∃ ψ : RingAut Ω, ∀ q,
      ψ (MvPolynomial.aeval ((↑) : s → Ω) q) = MvPolynomial.aeval ((↑) : s → Ω) (τ q) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω (hs.1.aevalEquiv.symm.toRingEquiv.trans
    (τ.trans hs.1.aevalEquiv.toRingEquiv)), fun q => ?_⟩
  rw [← hs.1.algebraMap_aevalEquiv, ← hs.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem exists_aut_extending_conjugation (e : rational_alg_closure →+* Ω) (σ : RingAut rational_alg_closure) :
    ∃ ψ : RingAut Ω, ∀ a, ψ (e a) = e (σ a) := by
  let := e.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis rational_alg_closure Ω
  obtain ⟨ψ, h⟩ := exists_aut_preserving_polynomial_eval hs (MvPolynomial.mapEquiv s σ)
  exact ⟨ψ, fun a => by simpa using! h (MvPolynomial.C a)⟩

end ExplicitBounds_1.torsion_conjecture

namespace ExplicitBounds_1.torsion_conjecture

variable {p : ℕ} [Fact p.Prime]

theorem exists_automorphism_between_embeddings {Ω : Type} [Field Ω] [CharZero Ω]
    (e e' : rational_alg_closure →+* Ω) :
    ∃ σ : RingAut rational_alg_closure, ∀ z, e (σ z) = e' z := by
  have : IsAlgClosure ℚ rational_alg_closure := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ rational_alg_closure := IsAlgClosure.isGalois ℚ rational_alg_closure
  let _ : Algebra rational_alg_closure Ω := e.toAlgebra
  have : IsScalarTower ℚ rational_alg_closure Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨(e'.toRatAlgHom.restrictNormal' rational_alg_closure).toRingEquiv,
    fun z => e'.toRatAlgHom.restrictNormal_commutes rational_alg_closure z⟩

end ExplicitBounds_1.torsion_conjecture

end
