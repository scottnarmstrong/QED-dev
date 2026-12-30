# The four-loop groups one by one

[Campaign HQ](../../README.md#the-891-diagrams-by-group) · [Campaign status](STATUS.md)

The 891 four-loop diagrams without lepton-mass dependence fall into 13 groups, according to where closed electron loops appear in them. For every group, and in
group V for set 3 and for the other five sets together, Lean proves that the contribution exists and lies in an explicit interval, including the counterterms and
the removal of all regulators. The numbers below are the centers of these intervals.

## Groups I and II

With their counterterms, the groups I(a), I(b), II(a) and II(c) have a well-defined
contribution when the regulators are removed, and it lies between $-0.477732267266949$ and $-0.477732267266946$
([theorems](../../QED/FourLoop/Results/GroupCoefficients.lean), [audit](FOUR55-AUDIT.md)). Each of the four groups has
its own theorem and its own coefficient, and these [statements are frozen](../../QED/Frozen/FourLoop). The groups are defined by the shape of their diagrams, and the counterterm parts that
belong to II(a) and II(c) are defined by the on-shell conditions, as at three loops. The coefficients of I(a), I(b) and II(c) are
exact formulas; that of II(a) is a one-dimensional integral.

Group II(b), with its counterterms, also has a well-defined contribution. It is
$-0.027675227696748088219826119099300416292261147$ with an error of at most $10^{-44}$
([theorem](../../QED/FourLoop/SetTwoB/TwinDecimals.lean), [audit](FOUR-IIB-AUDIT.md)). The proof reduces the diagrams to
a system of linear differential equations and checks approximate solutions of it with exact integer arithmetic in Lean's
kernel.

Group I(c) contributes $0.0111309139875173888309565009205701481234460640064101$ with an error of at most $10^{-51}$
([theorem](../../QED/FourLoop/SetOneC/Decimals.lean)).

Group I(d) contributes $0.049513202559526235110472234651204851710453970905483753987023$ with an error of at most $2\cdot10^{-60}$
([theorem](../../QED/FourLoop/SetOneD/Decimals.lean), [audit](FOUR-ID-DECIMALS-AUDIT.md)). Its proof writes the three-loop correction to the photon
in terms of 38 basic integrals, proves their differential equations in Lean and solves them with exact integer arithmetic.

## Group III

Group III, 150 diagrams, contributes $1.4176872207118167212896498494741339359777867083841036$ with an error of at most $10^{-50}$
([theorem](../../QED/FourLoop/SetThree/Decimals.lean), [audit](FOUR-III-DECIMALS-AUDIT.md)). Its proof writes the three-loop vertex with a
massive photon in terms of 91 basic integrals, proves the differential equations for them in Lean and follows the solution
through all photon masses with exact integer arithmetic.

## Group IV: light-by-light scattering

Group IV(a), 18 diagrams, contributes $0.5988420720314218204646495132017477278361449958473783923$ with an error of at most $10^{-50}$
([theorem](../../QED/FourLoop/LoopA/NumA/Decimals.lean), [audit](FOUR-IVA-DECIMALS-AUDIT.md)). It is light-by-light scattering with an electron
loop on one of the photons. Its proof writes the contribution as an integral over the mass of one photon, proves the differential equations of
57 functions of this mass in Lean and follows an approximate solution of the adjoint equations from infinity to the mass 0 with exact arithmetic.
The 144 files of this proof compile in 51 minutes of processor time.

Group IV(b), 60 diagrams, contributes $0.8222844858110343467198940487995984226061548580473461053$ with an error of at most $10^{-50}$
([theorem](../../QED/FourLoop/LoopB/NumB/Decimals.lean), [audit](FOUR-IVB-DECIMALS-AUDIT.md)). It is light-by-light scattering with one more photon inside the
closed loop. Its proof writes the contribution as a limit of dimensionally regularized integrals, computes the traces in Lean, reduces them to
basic integrals with stored certificates, and follows a system of differential equations in the mass of the closed loop from the electron mass to infinity.

Group IV(c), 48 diagrams, contributes $-1.1388228764599745055631544311811117074240321807173871074$ with an error of at most $10^{-50}$
([theorem](../../QED/FourLoop/LoopC/NumC/Decimals.lean), [audit](FOUR-IVC-DECIMALS-AUDIT.md)). It is light-by-light scattering with one more photon on the
line of the electron. Its proof has the same steps as the one for IV(b), with 210 basic integrals.

Group IV(d), 18 diagrams, contributes $-0.9906072608645523150411824758677619502137030203763828220$ with an error of at most $10^{-50}$
([theorem](../../QED/FourLoop/LoopD/NumD/Decimals.lean), [audit](FOUR-IVD-DECIMALS-AUDIT.md)). Here the light-by-light loop is inside the line of the
electron, and the external field acts on that line. The proof has the same steps, with 298 basic integrals and one combination of eleven more. Two of the
basic integrals are known exactly for a heavy closed loop; the value of one of them contains $\zeta(5)$.

## Group V: no electron loops

Set 3 of group V in Laporta's numbering, 40 diagrams, contributes $-0.621921063535072522104091223479317643540828610974672004396895089802$ with an error of at most $10^{-50}$
([theorem](../../QED/FourLoop/GroupV/SetThree/Coefficient.lean), [audit](FOUR-V-SET3-AUDIT.md)). These are the diagrams in which one photon passes across the
external vertex, one photon lies on one side of it and two lie on the other. Their counterterms are included. The proof writes the contribution as a limit of
dimensionally regularized integrals, computes the traces in Lean, reduces them to 123 integrals with stored certificates, and solves the differential equations
of 358 functions of the momentum. It is one of the sets that Laporta lists as gauge invariant; Lean computes it in Feynman gauge and proves nothing about other gauges.

The other 478 diagrams of group V, sets 1, 2, 4, 5 and 6, are computed as one sum. Together they contribute
$-1.5549449642044675553391681324165762951294268235891631744640396548$ with an error of at most $8\cdot10^{-51}$
([theorem](../../certificates/group-v-478/theorems/FinalOtherFive.lean), [record](FOUR-V-478.md)). The proof has the same steps as the one for set 3, with 283 final
integrals and a system of 857 differential equations. With set 3, all 518 diagrams of group V contribute
$-2.176866027739540077443259355895893938670255434563835178860934744602$ with an error of at most $10^{-50}$
([theorem](../../certificates/group-v-478/theorems/FinalGroupV.lean)). Lean also proves that the contribution of the group exists, is unique and is the sum of the
contributions of the six sets ([general theorems](FOUR-V-GENERAL.md)).

## The sum of all groups

Lean adds the groups: the four-loop coefficient without lepton masses exists, is unique and lies within $9.9\cdot10^{-32}$ of
$-1.91224576492644557415264716743983$. The error comes almost entirely from group II(a), whose number was proved to fewer decimals than the others. Laporta's published
value lies in this interval. The theorem is about the sum of the vertex diagrams that define the magnetic moment
([general part](../../QED/GradedProof/Lande/HeadlineFourPauli.lean), [final theorem](../../certificates/group-v-478/theorems/WholeSumFinal.lean)).
The [record of the 478 diagrams](FOUR-V-478.md#the-build-and-its-checks) says how the files were compiled and checked.

## Exact formulas for IV(b), IV(c) and IV(d)

The groups IV(b), IV(c) and IV(d), 126 diagrams, have exact formulas: the contribution of each group is an explicit, absolutely convergent
integral, proved from the Feynman rules ([IV(b)](../../QED/FourLoop/SetFour/LoopGroupB.lean), [IV(c)](../../QED/FourLoop/SetFour/OpenGroup.lean),
[IV(d)](../../QED/FourLoop/SetFour/InnerGroup.lean); audits [IV(b), IV(c)](FOUR-IVBC-AUDIT.md), [IV(d)](FOUR-IVD-AUDIT.md)).
Decimals are proved for all three.

For these three groups Lean also proves the step from which the decimals are computed: a number is the contribution of the group exactly when
an explicit finite sum of dimensionally regularized integrals tends to it as the dimension goes to four, through irrational values above four ([IV(b)](../../QED/FourLoop/LoopB/LinkGroup.lean),
[IV(c)](../../QED/FourLoop/LoopC/LinkGroup.lean), [IV(d)](../../QED/FourLoop/LoopD/LinkGroup.lean)). This gives no decimals by itself.

The statements for the groups I(c), I(d), II(b), III, IV and V and for the sum of all groups are not frozen yet.

## What makes a group easy or hard

- **Groups I and II: electron loops on a one- or two-loop vertex (79 diagrams).** An electron loop on a photon
  line acts like giving that photon a mass and then averaging over the mass. This turns a four-loop diagram into a
  one- or two-loop diagram with a massive photon, which we know how to handle from three loops. The exception is
  I(d), with I(c) close behind: they need the three-loop correction to the photon itself, as a function of energy.
  All 79 diagrams have a proved number now.
- **Group III: one electron loop on a three-loop vertex (150 diagrams).** The same idea works, but the vertex is now the
  hardest part of the three-loop calculation, the 50 diagrams without electron loops. We need it for every
  photon mass, not only for mass zero. All 150 diagrams have a proved number now.
- **Group IV: light-by-light scattering (144 diagrams).** Here photons are joined through a closed electron loop with four or
  more photons attached. At three loops there were 6 such diagrams, and most of these are the same diagrams with one more loop. Single
  diagrams have infinities that cancel only in the right sums, so the diagrams must be grouped before they are
  estimated.
- **Group V: no electron loops (518 diagrams).** This was the real obstacle. No electron loop means that the massive-photon
  idea does not apply. All four photons are attached to one electron line, in 74 basic
  patterns (47 up to mirror image), with overlapping infinities. This is where Laporta's reduction is needed, and
  this group has the largest contribution. Laporta divides
  it into six sets by the number of photons on the two sides of the external vertex and across it. Set 3 in his numbering, 40 diagrams, has a number of its own. The other five sets, 478 diagrams, are computed as one sum.
