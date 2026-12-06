/-
  Check.lean — ties the proofs to the frozen statements in Statement.lean.
  Each `example` typechecks only if the proved theorem has exactly the type of the frozen
  (sorry'd) statement; then we print the axioms of the proofs.
-/
import IPMult.Statement
import IPMult.Main
import IPMult.Seq

open IPMult

example : type_of% @IPMult.IP_uncorrelated_multiplicative :=
  IPMult.IP_uncorrelated_multiplicative_proved
example : type_of% @IPMult.liouville_IP := IPMult.liouville_IP_proved
example : type_of% @IPMult.moebius_IP := IPMult.moebius_IP_proved
example : type_of% @IPMult.seq_uncorrelated_multiplicative :=
  IPMult.seq_uncorrelated_multiplicative_proved

#print axioms IPMult.IP_uncorrelated_multiplicative_proved
#print axioms IPMult.liouville_IP_proved
#print axioms IPMult.moebius_IP_proved
#print axioms IPMult.seq_uncorrelated_multiplicative_proved
#print axioms IPMult.kbsz
#print axioms IPMult.dilates_small
