import Mathlib.Data.Nat.Prime.Factorial
import P.EventuallyAndOfFieldExtensions_M24645

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1

open CategoryTheory AlgebraicGeometry MonObj

variable {O R T : Type} [CommRing O] [CommRing R] [CommRing T] {G : Over (Spec (.of O))}
    {C : Affine.RelativeAffineChart G.hom}
  {a : O →+* R} {b : O →+* T} {P Q : spec_over_field_1 a ⟶ G} {u v o : C.R →+* R}

variable (C) in
def represents_in_ratio_cover (P : spec_over_field_1 a ⟶ G) (u : C.R →+* R) : Prop :=
  P.left = Affine.spec_map_1 u ≫ C.ι

theorem represents_in_ratio_cover.ratio_cover_comp_algebra_map (h : represents_in_ratio_cover C P u) : u.comp (algebraMap O C.R) = a :=
  Affine.spec_map_injective_1 (by
    rw [Affine.spec_map_comp_3, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P)

theorem represents_in_ratio_cover.plane_interpolation_bound (h : represents_in_ratio_cover C P u) (h' : represents_in_ratio_cover C P v) : u = v :=
  Affine.spec_map_comp_injective C.ι (h.symm.trans h')

theorem represents_in_ratio_cover.eq (h : represents_in_ratio_cover C P u) (h' : represents_in_ratio_cover C Q u) : P = Q :=
  Over.OverMorphism.ext (h.trans h'.symm)

theorem represents_in_ratio_cover.map (h : represents_in_ratio_cover C P u) (ψ : R →+* T) (e : ψ.comp a = b) :
    represents_in_ratio_cover C (spec_over_field_map ψ e ≫ P) (ψ.comp u) := by
  change Affine.spec_map_1 ψ ≫ P.left = _
  rw [Affine.spec_map_comp_3, Category.assoc]
  exact congrArg _ h

theorem represents_in_ratio_cover.congr (h : represents_in_ratio_cover C P u) (e : P = Q) : represents_in_ratio_cover C Q u := e ▸ h

theorem represents_in_ratio_cover.lift {ψ : R →+* T} {e : ψ.comp a = b} {w : C.R →+* T} (h : represents_in_ratio_cover C
    (spec_over_field_map ψ e ≫ P) w)
    (lie_bracket_intertwining : Function.Surjective ψ) (nil : ∀ x, ψ x = 0 → x * x = 0) : ∃ u, represents_in_ratio_cover C P u :=
  Affine.exists_spec_map_factorization C.ι _ (by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap ψ) := by
      rw [range_comap_of_surjective _ _ lie_bracket_intertwining]
      exact fun x hx => (p.2.mem_or_mem (nil x hx ▸ zero_mem _)).elim id id
    exact ⟨Affine.spec_map_1 w q, (congrArg (fun f => f q) h.symm :)⟩)

private theorem exists_point_represented_in_ratio_cover (e : u.comp (algebraMap O C.R) = a) :
    ∃ P : spec_over_field_1 a ⟶ G, represents_in_ratio_cover C P u :=
  ⟨Over.homMk (Affine.spec_map_1 u ≫ C.ι) (by
    rw [Category.assoc, C.comp, ← Affine.spec_map_comp_3, e]
    rfl), rfl⟩

def congruent_triples (J : Ideal R) : Subring (Fin 3 → R) where
  carrier := {x | ∀ i, x i - x 1 ∈ J}
  mul_mem' hx hy i := Ideal.mul_sub_mul_mem J (hx i) (hy i)
  one_mem' i := by simp
  add_mem' hx hy i := by simpa only [Pi.add_apply, add_sub_add_comm] using add_mem (hx i) (hy i)
  zero_mem' i := by simp
  neg_mem' hx i := by simpa only [Pi.neg_apply, neg_sub_neg, neg_sub] using neg_mem (hx i)

def square_zero_ring_hom {J : Ideal R} (blo_104 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) : congruent_triples J →+* R where
  toFun x := x.1 0 - x.1 1 + x.1 2
  map_one' := by simp
  map_mul' x y := by
    simp only [Subring.coe_mul, Pi.mul_apply]
    linear_combination -blo_104 _ (x.2 0) _ (y.2 2) - blo_104 _ (x.2 2) _ (y.2 0)
  map_zero' := by simp
  map_add' x y := by
    simp only [Subring.coe_add, Pi.add_apply]
    ring

theorem exists_common_square_zero_extension {J : Ideal R} (blo_104 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) {u v o : T →+* R}
    (hu : u.comp b = o.comp b)
    (wed_100 : v.comp b = o.comp b) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x, v x - o x ∈ J) :
    ∃ (S : Type) (_ : CommRing S) (π₀ π₁ π₂ σ : S →+* R) (U V : T →+* S), V.comp b = U.comp b ∧
      Function.Surjective π₁ ∧ (∀ x, π₁ x = 0 → x * x = 0) ∧ (∀ x, σ x = π₀ x - π₁ x + π₂ x) ∧
      π₀.comp U = u ∧ π₁.comp U = o ∧ π₂.comp U = o ∧ π₀.comp V = o ∧ π₁.comp V = o ∧
        π₂.comp V = v := by
  let π : Fin 3 → congruent_triples J →+* R :=
    fun i => (Pi.evalRingHom (fun _ => R) i).comp (congruent_triples J).subtype
  refine ⟨congruent_triples J, inferInstance, π 0, π 1, π 2, square_zero_ring_hom blo_104,
    (RingHom.pi ![u, o, o]).codRestrict _ fun x i => by fin_cases i <;> simp [hu' x],
    (RingHom.pi ![o, o, v]).codRestrict _ fun x i => by fin_cases i <;> simp [hv' x],
    RingHom.ext fun x => Subtype.ext (funext fun i => ?_), fun x => ⟨⟨fun _ => x, fun i => by
      simp⟩, rfl⟩,
    fun x hx => ?_, fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl,
      RingHom.ext fun _ => rfl,
    RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl⟩
  · fin_cases i
    exacts [(RingHom.congr_fun hu x).symm, rfl, RingHom.congr_fun wed_100 x]
  · have m := fun i => x.2 i
    simp only [show x.1 1 = 0 from hx, sub_zero] at m
    exact Subtype.ext (funext fun i => blo_104 _ (m i) _ (m i))

variable [GrpObj G]

theorem represents_in_ratio_cover.mul {J : Ideal R} (blo_104 : ∀ x ∈ J, ∀ y ∈ J,
    x * y = 0) (ho : represents_in_ratio_cover C (1 : spec_over_field_1 a ⟶ G) o)
    (hu : represents_in_ratio_cover C P u) (wed_100 : represents_in_ratio_cover C Q v) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x,
      v x - o x ∈ J) :
    ∃ w, represents_in_ratio_cover C (P * Q) w ∧ ∀ x, w x = u x - o x + v x := by
  obtain ⟨S, _, π₀, π₁, π₂, σ, U, V, k, lie_bracket_intertwining, nil, hσ, u₀, u₁, finite_index_system_data, v₀, v₁, v₂⟩ := exists_common_square_zero_extension blo_104
    (hu.ratio_cover_comp_algebra_map.trans ho.ratio_cover_comp_algebra_map.symm)
      (wed_100.ratio_cover_comp_algebra_map.trans ho.ratio_cover_comp_algebra_map.symm) hu' hv'
  obtain ⟨P', hP⟩ := exists_point_represented_in_ratio_cover (u := U) rfl
  obtain ⟨Q', hQ⟩ := exists_point_represented_in_ratio_cover k
  have e : ∀ (ψ : S →+* R) {P Q : spec_over_field_1 a ⟶ G} {u v}, represents_in_ratio_cover C P u →
    represents_in_ratio_cover C Q v →
      ψ.comp U = u → ψ.comp V = v → ∃ s, spec_over_field_map ψ s ≫ (P' * Q') = P * Q := by
    rintro ψ P Q _ _ hu wed_100 rfl rfl
    exact ⟨hu.ratio_cover_comp_algebra_map, by rw [comp_mul, (hP.map ψ _).eq hu, (hQ.map ψ _).eq wed_100]⟩
  obtain ⟨s₀, e₀⟩ := e π₀ hu ho u₀ v₀
  obtain ⟨s₁, e₁⟩ := e π₁ ho ho u₁ v₁
  obtain ⟨s₂, e₂⟩ := e π₂ ho wed_100 finite_index_system_data v₂
  simp only [RingHom.ext_iff, RingHom.comp_apply] at u₀ u₁ finite_index_system_data v₀ v₁ v₂
  obtain ⟨s₃, e₃⟩ := e σ hu wed_100 (RingHom.ext fun x => by simp [*]) (RingHom.ext fun x => by simp [*])
  rw [_root_.mul_one] at e₀ e₁
  rw [_root_.one_mul] at e₂
  obtain ⟨W, hW⟩ := (ho.congr e₁.symm).lift lie_bracket_intertwining nil
  refine ⟨_, (hW.map _ s₃).congr e₃, fun x => ?_⟩
  rw [hu.plane_interpolation_bound ((hW.map _ s₀).congr e₀), ho.plane_interpolation_bound ((hW.map _ s₁).congr e₁),
    wed_100.plane_interpolation_bound ((hW.map _ s₂).congr e₂)]
  exact hσ _

theorem represents_in_ratio_cover.pow {J : Ideal R} (blo_104 : ∀ x ∈ J, ∀ y ∈ J,
    x * y = 0) (ho : represents_in_ratio_cover C (1 : spec_over_field_1 a ⟶ G) o)
    (hu : represents_in_ratio_cover C P u) (hu' : ∀ x, u x - o x ∈ J) (n : ℕ) :
    ∃ w, represents_in_ratio_cover C (P ^ n) w ∧ ∀ x, w x - o x = n * (u x - o x) := by
  induction n with
  | zero => exact ⟨o, pow_zero P ▸ ho, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    obtain ⟨w', k, k'⟩ := ho.mul blo_104 hw hu (fun x => hw' x ▸ J.mul_mem_left _ (hu' x)) hu'
    exact ⟨w', pow_succ P n ▸ k, fun x => by rw [k', hw']; push_cast; ring⟩

theorem torsion_eq_one_of_reduction [IsProper G.hom] [IsLocalRing R] {n : ℕ} (hn : IsUnit (n : R))
    (hP : P ^ n = 1)
    (red : spec_over_field_map (IsLocalRing.residue R) rfl ≫ P = 1) : P = 1 := by
  obtain ⟨_, -, C, hC⟩ := Affine.exists_relative_affine_cover G.hom
  obtain ⟨j, hj⟩ := hC ((1 : spec_over_field_1 a ⟶ G).left (IsLocalRing.closedPoint R))
  obtain ⟨o, ho⟩ : ∃ o, represents_in_ratio_cover (C j) (1 : spec_over_field_1 a ⟶ G) o :=
    Affine.exists_affine_factorization_of_closed_point _ _ hj
  have ho' := ho.map (IsLocalRing.residue R) rfl
  rw [comp_one, ← red] at ho'
  obtain ⟨u, hu⟩ : ∃ u, represents_in_ratio_cover (C j) P u :=
    Affine.exists_affine_factorization_of_closed_point _ _ (by
    rw [← IsLocalRing.comap_closedPoint (IsLocalRing.residue R)]
    exact ⟨_, (congrArg (fun f => f (IsLocalRing.closedPoint _)) ho'.symm :)⟩)
  let I := Ideal.span (Set.range fun l => u ((C j).x l) - o ((C j).x l))
  have mem : ∀ x, u x - o x ∈ I := fun x => by
    induction (C j).gen.ge (Algebra.mem_top (x := x)) using Algebra.adjoin_induction with
    | mem x hx => exact hx.elim fun l e => e ▸ Ideal.subset_span ⟨l, rfl⟩
    | algebraMap r =>
      exact Ideal.Quotient.eq.1
        (congrArg _ (RingHom.congr_fun (hu.ratio_cover_comp_algebra_map.trans ho.ratio_cover_comp_algebra_map.symm) r))
    | add x y _ _ hx hy => simpa only [map_add, add_sub_add_comm] using add_mem hx hy
    | mul x y _ _ hx hy => simpa only [map_mul] using Ideal.mul_sub_mul_mem I hx hy
  let π := Ideal.Quotient.mk (I * I)
  have h₁ := ho.map π rfl
  rw [comp_one] at h₁
  obtain ⟨w, hw, hw'⟩ := h₁.pow (J := I.map π) (fun x hx y hy => by
    simpa [← Ideal.map_mul, π] using Ideal.mul_mem_mul hx hy) (hu.map π rfl)
    (fun x => (map_sub π _ _).symm ▸ Ideal.mem_map_of_mem π (mem x)) n
  rw [← comp_pow, hP, comp_one] at hw
  have bot : I = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I I
    (Submodule.fg_span (Set.finite_range _)) (Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      have := hw' ((C j).x l)
      rw [hw.plane_interpolation_bound h₁, sub_self, ← map_natCast π, eq_comm, (hn.map π).mul_right_eq_zero,
        sub_eq_zero] at this
      exact Ideal.Quotient.eq.1 this)) (Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
      exact Ideal.Quotient.eq.1 (RingHom.congr_fun ((hu.map _ rfl).plane_interpolation_bound ho') _)))
  exact hu.eq ((RingHom.ext fun x => sub_eq_zero.1 ((bot ▸ mem x :) : _ ∈ (⊥ : Ideal R)) : u = o) ▸
    ho)

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture
namespace NumberFieldEmbeddings_1

open CategoryTheory AlgebraicGeometry MonObj Obj

variable {K : faltings_data} [NumberField K]

noncomputable abbrev localRing_1 (w : faltings_base_field K) : ValuationSubring K :=
  (w.valuation K).valuationSubring

def abelian_variety_condition_2 (A : AbelianVariety_2 K) (w : faltings_base_field K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (localRing_1 w)))), IsProper G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (spec_map (localRing_1 w).subtype)).mapGrp.obj G)

def finite_place_subring_valuation_extension : Prop :=
  ∀ (K : faltings_data) [NumberField K] (A : AbelianVariety_2 K) (w : faltings_base_field K),
  abelian_variety_condition_2 A w → padic_embedding_condition A w

noncomputable def finite_place_subring {p : ℕ} [Fact p.Prime] (e : base_field →+* PadicAlgCl p) :
    ValuationSubring base_field :=
  ((NormedField.valuation (K := PadicAlgCl p)).comap e).valuationSubring

theorem mem_finite_place_subring_iff {p : ℕ} [Fact p.Prime] {e : base_field →+* PadicAlgCl p} {z : base_field} :
    z ∈ finite_place_subring e ↔ ‖e z‖ ≤ 1 := Iff.rfl

private theorem mem_maximal_ideal_iff_norm_lt_one_1 {p : ℕ} [Fact p.Prime] {e : base_field →+* PadicAlgCl p}
    {z : finite_place_subring e} :
    z ∈ IsLocalRing.maximalIdeal (finite_place_subring e) ↔ ‖e z‖ < 1 :=
  Valuation.mem_maximalIdeal_iff _ _

omit [NumberField K] in
theorem residue_group_base_change {O : ValuationSubring K} {A : AbelianVariety_2 K}
    {G : Grp (Over (Spec (.of O)))} [IsProper G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (spec_map O.subtype)).mapGrp.obj G)
      {R : ValuationSubring base_field} {a : O →+* R}
    (ha : R.subtype.comp a = (algebraMap K base_field).comp O.subtype) :
    ∃ j : (spec_over_field_1 a ⟶ G.X) →* (spec_over_field_1 (algebraMap K base_field) ⟶ A.X), Function.Bijective j ∧
      ∀ (ρ : R →+* R) (g : base_field →+* base_field) h h', R.subtype.comp ρ = g.comp R.subtype →
        ∀ x, j (spec_over_field_map ρ h ≫ x) = spec_over_field_map g h' ≫ j x := by
  let adj := Over.mapPullbackAdj (spec_map O.subtype)
  let κ : (Over.map (spec_map O.subtype)).obj (spec_over_field_1 (algebraMap K base_field)) ⟶ spec_over_field_1
    a :=
    Over.homMk (spec_map R.subtype) ((Affine.spec_map_comp_3 _ _).symm.trans
      ((congrArg Affine.spec_map_1 ha).trans (Affine.spec_map_comp_3 _ _)))
  have : IsDominant (spec_map R.subtype) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 R.subtype_injective).le.trans bot_le)⟩
  have bij : Function.Bijective fun x : spec_over_field_1 a ⟶ G.X => κ ≫ x := by
    refine ⟨fun x y e => ?_, fun P => ?_⟩
    · exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (.of R)) G.X.hom
        ((Over.w x).trans (Over.w y).symm) (spec_map R.subtype) (congrArg (·.left) e))
    · have w : P.left ≫ G.X.hom = Affine.spec_map_1 (R.subtype.comp a) :=
        (Over.w P).trans ((Over.w κ).symm.trans (Affine.spec_map_comp_3 _ _).symm)
      obtain ⟨Q, hQ⟩ := Affine.exists_valuation_ring_extension G.X.hom R a P.left w
      obtain ⟨a', ha'⟩ := Affine.exists_ring_hom_of_spec (Q ≫ G.X.hom)
      have w' : Affine.spec_map_1 (R.subtype.comp a') = Affine.spec_map_1 (R.subtype.comp a) := by
        rw [← w, hQ, Affine.spec_map_comp_3, ← ha']
        exact (Category.assoc _ _ _).symm
      obtain rfl : a' = a :=
        RingHom.ext fun z =>
        R.subtype_injective (RingHom.congr_fun (Affine.spec_map_injective_1 w') z)
      exact ⟨Over.homMk Q ha', Over.OverMorphism.ext hQ.symm⟩
  refine ⟨MonoidHom.mk' (fun x => adj.homEquiv _ _ (κ ≫ x) ≫ φ.inv.hom.hom) fun x y => ?_,
    ((Grp.forget _).mapIso φ).symm.homToEquiv.bijective.comp
      ((adj.homEquiv _ _).bijective.comp bij),
    fun ρ g h h' e x => ?_⟩
  · simp only [Adjunction.homEquiv_unit, comp_mul, Functor.map_mul]
    exact mul_comp _ _ φ.inv.hom.hom
  · have : κ ≫ spec_over_field_map ρ h = (Over.map _).map (spec_over_field_map g h') ≫ κ :=
      Over.OverMorphism.ext ((Affine.spec_map_comp_3 _ _).symm.trans
        ((congrArg Affine.spec_map_1 e).trans (Affine.spec_map_comp_3 _ _)))
    simp only [MonoidHom.mk'_apply]
    rw [← Category.assoc κ, this, Category.assoc, adj.homEquiv_naturality_left]
    exact Category.assoc _ _ _

theorem iterated_derivative_bound_of_abelian_condition : finite_place_subring_valuation_extension := by
  rintro K _ A w ⟨G, _, ⟨φ⟩⟩ g ⟨E, hg⟩ n P hn hP
  simp only [padic_galois_compatibility, pow_one] at hg
  have hw : w = Place_1.height_one_prime (E.e.comp (algebraMap K base_field)) := by
    ext z
    exact E.above z
  let a : localRing_1 w →+* finite_place_subring E.e :=
    ((algebraMap K base_field).comp (localRing_1 w).subtype).codRestrict _ fun z =>
    (Place_1.prime_valuation_le_one_iff_norm_le_one (E.e.comp (algebraMap K base_field))).1 (hw ▸ z.2)
  let ρ : finite_place_subring E.e →+* finite_place_subring E.e :=
    ((g.1 : base_field →+* base_field).comp (finite_place_subring E.e).subtype).codRestrict _ fun z => by
    simpa using add_mem (mem_finite_place_subring_iff.2 (hg z z.2).le) z.2
  have hρ : ρ.comp a = a := RingHom.ext fun z => Subtype.ext (g.2 _ z.1.2)
  obtain ⟨j, ⟨inj, lie_bracket_intertwining⟩, nat⟩ := residue_group_base_change φ (a := a) rfl
  obtain ⟨x, hx⟩ := lie_bracket_intertwining P.point_morphism_1
  have e : j (spec_over_field_map ρ hρ ≫ x / x) = (g • P - P).point_morphism_1 := by
    rw [map_div, nat ρ g.1 hρ (base_field_automorphism_comp_algebra_map g) rfl, hx]
    rfl
  have one := torsion_eq_one_of_reduction (P := spec_over_field_map ρ hρ ≫ x / x) (n := n)
    (by_contra fun u => hn ((E.above _).2 (by simpa using mem_maximal_ideal_iff_norm_lt_one_1.1 u)))
    (inj (by
      rw [map_pow, e, map_one]
      change n • (g • P - P) = 0
      rw [smul_sub, smul_comm, hP, smul_zero, sub_zero]))
    (by
      rw [GrpObj.comp_div, div_eq_one, ← Category.assoc]
      exact congrArg (· ≫ x) (Over.OverMorphism.ext ((Affine.spec_map_comp_3 _ _).symm.trans
        (congrArg Affine.spec_map_1 (RingHom.ext fun z =>
        Ideal.Quotient.eq.2 (mem_maximal_ideal_iff_norm_lt_one_1.2 (hg z z.2)))))))
  rw [one, map_one] at e
  exact sub_eq_zero.1 e.symm

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture
namespace NumberFieldEmbeddings_1

open NumberField

def iterated_derivative_bounds_outside_finite_set : Prop := ∀ (K : faltings_data) [NumberField K] (X : AbelianVariety_2 K),
  (∃ n, ∀ (w : faltings_base_field K) (E : PadicPlaceEmbedding w), n < E.p → padic_embedding_condition X w) ∧
    ∃ S : Finset (faltings_base_field K), ∀ w ∉ S, padic_embedding_condition X w

theorem sub_is_relative_derivation_iff {K : faltings_data} {w : faltings_base_field K} (E : PadicPlaceEmbedding w) (n : ℕ) :
    base_field_order_condition w n ↔ E.p ∣ n := by
  rw [base_field_order_condition, E.above, show ((((n : ℤ) : 𝓞 K) : K) : base_field) = (n : ℤ) from map_intCast
    (algebraMap (𝓞 K) base_field) n,
    map_intCast, Place_1.norm_int_cast_padic_closure_1, Padic.norm_intCast_lt_one_iff,
      Int.natCast_dvd_natCast]

theorem number_field_ideal_finset : iterated_derivative_bounds_outside_finite_set := by
  intro K _ X
  obtain ⟨m, hm⟩ := Affine.arithmetic_variety_condition_holds K ⟨X.X, X.grp, X.proper, X.integral⟩
  have key : ∀ w : faltings_base_field K, ¬ base_field_order_condition w m.factorial → padic_embedding_condition X w :=
    fun w hw g ⟨E, hg⟩ n P hn hP =>
    integral_realization_type.ext (hm E.p E.e (not_le.1 fun le =>
      hw ((sub_is_relative_derivation_iff E _).2 (Nat.dvd_factorial E.prime.1.pos le))) n
      (E.prime.1.coprime_iff_not_dvd.2 (mt (sub_is_relative_derivation_iff E n).2 hn)).symm g.1
      (by rintro _ ⟨z, rfl⟩; exact g.2 z z.2) hg P.point_morphism_1 hP)
  have fin := Ideal.finite_factors (I := Ideal.span {((m.factorial : ℤ) : 𝓞 K)}) (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast m.factorial_ne_zero)
  exact ⟨⟨m, fun w E lt => key w fun d => (E.prime.1.dvd_factorial.1 ((sub_is_relative_derivation_iff E _).1 d)).not_gt lt⟩,
    fin.toFinset, fun w hw => key w fun d => hw (fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 d))⟩

end NumberFieldEmbeddings_1

end
