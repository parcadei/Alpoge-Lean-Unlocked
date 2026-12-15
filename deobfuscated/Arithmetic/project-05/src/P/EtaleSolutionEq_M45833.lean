module
public import P.BaseChangeCompatibility_M89142
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace PolynomialGroupFunctor
variable (T : PolynomialGroupFunctor ρ)

private theorem etale_solution_eq {R : Type} [CommRing R] [Algebra k R] {P : T.WittCoordinateLift R} {j : Fin (r + 1)}
    {x y : Fin (r + 1) → R} (hx : T.EtaleSolution P j x) (hy : T.EtaleSolution P j y) : x = y := by
  have h := T.integral_scheme_condition_1 hx hy
  rwa [(T.etale_solution_reindex_iff hx).1, one_smul] at h

private theorem etale_solution_map {R S S' : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [CommRing S'] [Algebra k S'] (f : R →ₐ[k] S) (g : S →ₐ[k] S') {P : T.WittCoordinateLift R} {j : Fin (r + 1)}
    {x : Fin (r + 1) → S} (h : T.EtaleSolution (T.map f P) j x) : T.EtaleSolution (T.map (g.comp f) P) j fun l => g (x l) := by
  rw [← T.map_map]
  exact T.etale_solution_map_iff g h

private def polynomial_map_condition_2 {R : Type} [CommRing R] [Algebra k R] (P : T.WittCoordinateLift R) (b : Fin (r + 1))
    (q : MvPolynomial (Fin (r + 1)) k) {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) : Prop :=
  ∃ x, T.EtaleSolution (T.map f P) b x ∧ IsUnit (aeval x q)

end PolynomialGroupFunctor

private theorem is_unit_at_prime_iff {S : Type} [CommRing S] [Algebra k S] (m : Ideal S) [m.IsMaximal] (s : S) :
    IsUnit (IsScalarTower.toAlgHom k S (Localization.AtPrime m) s) ↔ s ∉ m := by
  rw [IsScalarTower.coe_toAlgHom', IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime m) m s]
  rfl

private theorem map_ideal_le_local_maximal_ideal {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (m : Ideal S) [m.IsMaximal] (f : R →ₐ[k] S) (J : Ideal R) (blo_104 : ∀ a ∈ J, f a ∈ m) :
    J.map ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) ≠ ⊤ := by
  intro h
  have hle : J.map ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, AlgHom.comp_apply,
      is_unit_at_prime_iff (k := k) m]
    exact not_not.2 (blo_104 a ha)
  rw [h, top_le_iff] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top hle

private theorem exists_localization_lift_of_unit {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (a : R)
    (f : R →ₐ[k] S) (ha : IsUnit (f a)) :
    ∃ g : Localization.Away a →ₐ[k] S, g.comp (IsScalarTower.toAlgHom k R (Localization.Away a)) = f := by
  refine ⟨IsLocalization.liftAlgHom (M := Submonoid.powers a) (f := f) ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hy
    simpa using ha.pow n
  · refine AlgHom.ext fun x => ?_
    simp [IsLocalization.lift_eq]

private theorem localization_away_clear_denominator {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] {a : R}
    {z : Localization.Away a} {d r' : R} (hd : d ∈ Submonoid.powers a)
    (hz : z * algebraMap R (Localization.Away a) d = algebraMap R (Localization.Away a) r')
    (g : Localization.Away a →ₐ[k] S) :
    IsUnit (g z) ↔ IsUnit (g (algebraMap R (Localization.Away a) r')) := by
  have hu : IsUnit (g (algebraMap R (Localization.Away a) d)) :=
    (IsLocalization.map_units (Localization.Away a) (⟨d, hd⟩ : Submonoid.powers a)).map g
  rw [← hz, map_mul, IsUnit.mul_iff]
  exact ⟨fun h => ⟨h, hu⟩, fun h => h.1⟩

theorem PolynomialGroupFunctor.exists_ideal_detecting_etale_solution (T : PolynomialGroupFunctor ρ) {R : Type} [CommRing R] [Algebra k R]
    (P : T.WittCoordinateLift R) (b : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) k) :
    ∃ I : Ideal R, ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
      (∃ x, T.EtaleSolution (T.map f P) b x ∧ IsUnit (aeval x q)) ↔ I.map f = ⊤ := by
  obtain ⟨h_loc_6223, h_le_1237⟩ := T.isOpen P b
  refine ⟨Ideal.span {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), IsUnit (f a) →
    T.polynomial_map_condition_2 P b q f}, fun S _ _ f => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨x, hx, hxq⟩
    by_contra eva_108
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ eva_108
    have h_loc_1418 : h_loc_6223.map f = ⊤ := (h_le_1237 S f).1 ⟨x, hx⟩
    obtain ⟨a₀, ha₀, h_measurable_2⟩ : ∃ a₀ ∈ h_loc_6223, f a₀ ∉ m := by
      by_contra! H
      have h_le_8540 : h_loc_6223.map f ≤ m := Ideal.map_le_iff_le_comap.2 fun a ha => H a ha
      rw [h_loc_1418, top_le_iff] at h_le_8540
      exact hm.ne_top h_le_8540
    have hf₀ : IsUnit (IsScalarTower.toAlgHom k R (Localization.Away a₀) a₀) :=
      IsLocalization.Away.algebraMap_isUnit a₀
    obtain ⟨x₀, hx₀⟩ := (h_le_1237 _ (IsScalarTower.toAlgHom k R (Localization.Away a₀))).2
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha₀) hf₀)
    obtain ⟨⟨r₀, d, hd⟩, hz⟩ := IsLocalization.surj (Submonoid.powers a₀) (aeval x₀ q)
    have key : ∀ (S' : Type) [CommRing S'] [Algebra k S'] (f' : R →ₐ[k] S')
        (h : Localization.Away a₀ →ₐ[k] S'), h.comp (IsScalarTower.toAlgHom k R (Localization.Away a₀)) = f' →
        T.EtaleSolution (T.map f' P) b (fun l => h (x₀ l)) ∧
          (IsUnit (aeval (fun l => h (x₀ l)) q) ↔ IsUnit (f' r₀)) := by
      intro S' _ _ f' h hh
      subst hh
      refine ⟨T.etale_solution_map _ h hx₀, ?_⟩
      rw [← comp_aeval_apply]
      exact localization_away_clear_denominator hd hz h
    have hlo_168 : a₀ * r₀ ∈ {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), IsUnit (f a) →
        T.polynomial_map_condition_2 P b q f} := by
      intro S' _ _ f' hu
      rw [map_mul, IsUnit.mul_iff] at hu
      obtain ⟨h, hh⟩ := exists_localization_lift_of_unit a₀ f' hu.1
      exact ⟨_, (key S' f' h hh).1, (key S' f' h hh).2.2 hu.2⟩
    haveI := hm
    obtain ⟨h, hh⟩ := exists_localization_lift_of_unit a₀ ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f)
      ((is_unit_at_prime_iff (k := k) m _).2 h_measurable_2)
    obtain ⟨hat, hiff⟩ := key _ _ h hh
    have h_loc_24338 := T.etale_solution_eq hat (T.etale_solution_map f _ hx)
    have hr₀ := hiff.1 (by rw [h_loc_24338, ← comp_aeval_apply]; exact hxq.map _)
    have hmem : f (a₀ * r₀) ∈ m := hle (Ideal.mem_map_of_mem f (Ideal.subset_span hlo_168))
    rw [map_mul] at hmem
    exact (hm.isPrime.mem_or_mem hmem).elim h_measurable_2 ((is_unit_at_prime_iff (k := k) m _).1 hr₀)
  · have loc : ∀ (m : Ideal S) [m.IsMaximal],
        T.polynomial_map_condition_2 P b q ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) := by
      intro m hm
      obtain ⟨a, ha, ham⟩ : ∃ a ∈ {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
          IsUnit (f a) → T.polynomial_map_condition_2 P b q f}, f a ∉ m := by
        by_contra! H
        have hle : (Ideal.span {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
            IsUnit (f a) → T.polynomial_map_condition_2 P b q f}).map f ≤ m :=
          Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun a ha => H a ha)
        rw [h, top_le_iff] at hle
        exact hm.ne_top hle
      exact ha _ _ ((is_unit_at_prime_iff (k := k) m _).2 ham)
    obtain ⟨x, hx⟩ : ∃ x, T.EtaleSolution (T.map f P) b x := by
      refine (h_le_1237 S f).2 (by_contra fun eva_108 => ?_)
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ eva_108
      haveI := hm
      obtain ⟨y, hy, -⟩ := loc m
      exact map_ideal_le_local_maximal_ideal m f h_loc_6223 (fun a ha => hle (Ideal.mem_map_of_mem f ha)) ((h_le_1237 _ _).1 ⟨y, hy⟩)
    refine ⟨x, hx, by_contra fun h_loc_6260 => ?_⟩
    obtain ⟨m, hm, hqm⟩ := exists_max_ideal_of_mem_nonunits h_loc_6260
    haveI := hm
    obtain ⟨y, hy, polynomial_descent_of_dehomogenization⟩ := loc m
    rw [T.etale_solution_eq hy (T.etale_solution_map f _ hx), ← comp_aeval_apply] at polynomial_descent_of_dehomogenization
    exact (is_unit_at_prime_iff (k := k) m _).1 polynomial_descent_of_dehomogenization hqm

end Corollaries_1.LogCotangent_1
