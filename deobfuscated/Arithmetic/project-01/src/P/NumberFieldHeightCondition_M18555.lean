module
public import P.EllipticPointFieldDiscriminantControl_M31787
public import P.DedekindPrimeOfValuationCondition_M41192

@[expose] public section

noncomputable section

namespace w_arith.number_field_dedekind_domain_condition

open AbcStatement_1 w_arith.uniform_boundedness_of_preperiodic_points IsDedekindDomain NumberField Real Module Height

def number_field_height_condition_28 : Prop :=
  dedekind_ideal_condition_9 → homogeneous_nonvanishing_transfer → elliptic_point_field_discriminant_control → dedekind_number_field_hypothesis_1 → dedekind_prime_condition → radical_bound_by_quartic_height →
    lang_silverman_condition

def number_field_degree_condition_15 : Prop := lang_silverman_condition → lang_silverman_condition_1

end w_arith.number_field_dedekind_domain_condition
