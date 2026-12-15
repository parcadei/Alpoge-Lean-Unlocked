import P.WittCoordinateLift_M77920
import P.MapAevalEqZeroOfKerLe_M94108

namespace NumberFieldEmbeddings_1

open CategoryTheory AlgebraicGeometry Eff_100 int_106.EffectiveFaltings_1 MonObj

variable {O R T : Type} [CommRing O] [CommRing R] [CommRing T] {G : Over (Spec (.of O))} {C : AnalyticLocalSection G.hom}
  {a : O →+* R} {b : O →+* T} {P Q : spec a ⟶ G} {u v o : C.R →+* R}

variable (C) in
def represents_in_ratio_cover (P : spec a ⟶ G) (u : C.R →+* R) : Prop := P.left = map_aeval_eq_zero_of_ker_le u ≫ C.ι

theorem represents_in_ratio_cover.ratio_cover_comp_algebra_map (h : represents_in_ratio_cover C P u) : u.comp (algebraMap O C.R) = a :=
  linearized_chart_injective (by
    rw [chart_comp, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P)

theorem represents_in_ratio_cover.plane_interpolation_bound (h : represents_in_ratio_cover C P u) (h' : represents_in_ratio_cover C P v) : u = v :=
  linearized_chart_injective_1 C.ι (h.symm.trans h')

theorem represents_in_ratio_cover.eq (h : represents_in_ratio_cover C P u) (h' : represents_in_ratio_cover C Q u) : P = Q :=
  Over.OverMorphism.ext (h.trans h'.symm)

theorem represents_in_ratio_cover.map (h : represents_in_ratio_cover C P u) (ψ : R →+* T) (e : ψ.comp a = b) :
    represents_in_ratio_cover C (induced_scheme_morphism_1 ψ e ≫ P) (ψ.comp u) := by
  change map_aeval_eq_zero_of_ker_le ψ ≫ P.left = _
  rw [chart_comp, Category.assoc]
  exact congrArg _ h

theorem represents_in_ratio_cover.congr (h : represents_in_ratio_cover C P u) (e : P = Q) : represents_in_ratio_cover C Q u := e ▸ h

theorem represents_in_ratio_cover.lift {ψ : R →+* T} {e : ψ.comp a = b} {w : C.R →+* T} (h : represents_in_ratio_cover C (induced_scheme_morphism_1 ψ e ≫ P) w)
    (lie_bracket_intertwining : Function.Surjective ψ) (nil : ∀ x, ψ x = 0 → x * x = 0) : ∃ u, represents_in_ratio_cover C P u :=
  differential_cover_transform C.ι _ (by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap ψ) := by
      rw [range_comap_of_surjective _ _ lie_bracket_intertwining]
      exact fun x hx => (p.2.mem_or_mem (nil x hx ▸ zero_mem _)).elim id id
    exact ⟨map_aeval_eq_zero_of_ker_le w q, (congrArg (fun f => f q) h.symm :)⟩)

theorem exists_point_represented_in_ratio_cover (e : u.comp (algebraMap O C.R) = a) : ∃ P : spec a ⟶ G, represents_in_ratio_cover C P u :=
  ⟨Over.homMk (map_aeval_eq_zero_of_ker_le u ≫ C.ι) (by
    rw [Category.assoc, C.comp, ← chart_comp, e]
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

theorem exists_common_square_zero_extension {J : Ideal R} (blo_104 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) {u v o : T →+* R} (hu : u.comp b = o.comp b)
    (wed_100 : v.comp b = o.comp b) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x, v x - o x ∈ J) :
    ∃ (S : Type) (_ : CommRing S) (π₀ π₁ π₂ σ : S →+* R) (U V : T →+* S), V.comp b = U.comp b ∧
      Function.Surjective π₁ ∧ (∀ x, π₁ x = 0 → x * x = 0) ∧ (∀ x, σ x = π₀ x - π₁ x + π₂ x) ∧
      π₀.comp U = u ∧ π₁.comp U = o ∧ π₂.comp U = o ∧ π₀.comp V = o ∧ π₁.comp V = o ∧ π₂.comp V = v := by
  let π : Fin 3 → congruent_triples J →+* R := fun i => (Pi.evalRingHom (fun _ => R) i).comp (congruent_triples J).subtype
  refine ⟨congruent_triples J, inferInstance, π 0, π 1, π 2, square_zero_ring_hom blo_104,
    (RingHom.pi ![u, o, o]).codRestrict _ fun x i => by fin_cases i <;> simp [hu' x],
    (RingHom.pi ![o, o, v]).codRestrict _ fun x i => by fin_cases i <;> simp [hv' x],
    RingHom.ext fun x => Subtype.ext (funext fun i => ?_), fun x => ⟨⟨fun _ => x, fun i => by simp⟩, rfl⟩,
    fun x hx => ?_, fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl,
    RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl⟩
  · fin_cases i
    exacts [(RingHom.congr_fun hu x).symm, rfl, RingHom.congr_fun wed_100 x]
  · have m := fun i => x.2 i
    simp only [show x.1 1 = 0 from hx, sub_zero] at m
    exact Subtype.ext (funext fun i => blo_104 _ (m i) _ (m i))

variable [GrpObj G]

theorem represents_in_ratio_cover.mul {J : Ideal R} (blo_104 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) (ho : represents_in_ratio_cover C (1 : spec a ⟶ G) o)
    (hu : represents_in_ratio_cover C P u) (wed_100 : represents_in_ratio_cover C Q v) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x, v x - o x ∈ J) :
    ∃ w, represents_in_ratio_cover C (P * Q) w ∧ ∀ x, w x = u x - o x + v x := by
  obtain ⟨S, _, π₀, π₁, π₂, σ, U, V, k, lie_bracket_intertwining, nil, hσ, u₀, u₁, finite_index_system_data, v₀, v₁, v₂⟩ := exists_common_square_zero_extension blo_104
    (hu.ratio_cover_comp_algebra_map.trans ho.ratio_cover_comp_algebra_map.symm) (wed_100.ratio_cover_comp_algebra_map.trans ho.ratio_cover_comp_algebra_map.symm) hu' hv'
  obtain ⟨P', hP⟩ := exists_point_represented_in_ratio_cover (u := U) rfl
  obtain ⟨Q', hQ⟩ := exists_point_represented_in_ratio_cover k
  have e : ∀ (ψ : S →+* R) {P Q : spec a ⟶ G} {u v}, represents_in_ratio_cover C P u → represents_in_ratio_cover C Q v →
      ψ.comp U = u → ψ.comp V = v → ∃ s, induced_scheme_morphism_1 ψ s ≫ (P' * Q') = P * Q := by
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
  rw [hu.plane_interpolation_bound ((hW.map _ s₀).congr e₀), ho.plane_interpolation_bound ((hW.map _ s₁).congr e₁), wed_100.plane_interpolation_bound ((hW.map _ s₂).congr e₂)]
  exact hσ _

theorem represents_in_ratio_cover.pow {J : Ideal R} (blo_104 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) (ho : represents_in_ratio_cover C (1 : spec a ⟶ G) o)
    (hu : represents_in_ratio_cover C P u) (hu' : ∀ x, u x - o x ∈ J) (n : ℕ) :
    ∃ w, represents_in_ratio_cover C (P ^ n) w ∧ ∀ x, w x - o x = n * (u x - o x) := by
  induction n with
  | zero => exact ⟨o, pow_zero P ▸ ho, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    obtain ⟨w', k, k'⟩ := ho.mul blo_104 hw hu (fun x => hw' x ▸ J.mul_mem_left _ (hu' x)) hu'
    exact ⟨w', pow_succ P n ▸ k, fun x => by rw [k', hw']; push_cast; ring⟩

theorem torsion_eq_one_of_reduction [IsProper G.hom] [IsLocalRing R] {n : ℕ} (hn : IsUnit (n : R)) (hP : P ^ n = 1)
    (red : induced_scheme_morphism_1 (IsLocalRing.residue R) rfl ≫ P = 1) : P = 1 := by
  obtain ⟨_, -, C, hC⟩ := exists_affine_ratio_cover G.hom
  obtain ⟨j, hj⟩ := hC ((1 : spec a ⟶ G).left (IsLocalRing.closedPoint R))
  obtain ⟨o, ho⟩ : ∃ o, represents_in_ratio_cover (C j) (1 : spec a ⟶ G) o := evaluation_chart_integrability _ _ hj
  have ho' := ho.map (IsLocalRing.residue R) rfl
  rw [comp_one, ← red] at ho'
  obtain ⟨u, hu⟩ : ∃ u, represents_in_ratio_cover (C j) P u := evaluation_chart_integrability _ _ (by
    rw [← IsLocalRing.comap_closedPoint (IsLocalRing.residue R)]
    exact ⟨_, (congrArg (fun f => f (IsLocalRing.closedPoint _)) ho'.symm :)⟩)
  let I := Ideal.span (Set.range fun l => u ((C j).x l) - o ((C j).x l))
  have mem : ∀ x, u x - o x ∈ I := fun x => by
    induction (C j).gen.ge (Algebra.mem_top (x := x)) using Algebra.adjoin_induction with
    | mem x hx => exact hx.elim fun l e => e ▸ Ideal.subset_span ⟨l, rfl⟩
    | algebraMap r =>
      exact Ideal.Quotient.eq.1 (congrArg _ (RingHom.congr_fun (hu.ratio_cover_comp_algebra_map.trans ho.ratio_cover_comp_algebra_map.symm) r))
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
      rw [hw.plane_interpolation_bound h₁, sub_self, ← map_natCast π, eq_comm, (hn.map π).mul_right_eq_zero, sub_eq_zero] at this
      exact Ideal.Quotient.eq.1 this)) (Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
      exact Ideal.Quotient.eq.1 (RingHom.congr_fun ((hu.map _ rfl).plane_interpolation_bound ho') _)))
  exact hu.eq ((RingHom.ext fun x => sub_eq_zero.1 ((bot ▸ mem x :) : _ ∈ (⊥ : Ideal R)) : u = o) ▸ ho)

end NumberFieldEmbeddings_1
