#include <__fc_string_axiomatic.h>
/*@ requires 0 <= strlen(str) < 2147483647;
    requires \valid(str+(0..strlen(str)));
    requires \initialized(str+(0..strlen(str)));
    requires str[strlen(str)] == 0;
    requires \forall integer j; 0 <= j < strlen(str) ==> str[j] != 0;
    assigns \nothing;
    ensures \result == strlen(str);
*/
int strlen(char *str);
/*@ requires 0 <= strlen(txt) < 2147483647;
    requires \valid(txt+(0..strlen(txt)));
    requires \initialized(txt+(0..strlen(txt)));
    requires txt[strlen(txt)] == 0;
    requires \forall integer j; 0 <= j < strlen(txt) ==> txt[j] != 0;
    requires \forall integer j; 0 <= j < strlen(txt) ==> 0 <= txt[j] <= 127;
    assigns \nothing;
    ensures (\result == 1) <==> (strlen(txt) >= 1 &&
        (65 <= txt[strlen(txt)-1] <= 90 || 97 <= txt[strlen(txt)-1] <= 122) &&
        (strlen(txt) == 1 || txt[strlen(txt)-2] == 32));
*/
int p134_check_if_last_char_is_a_letter(char *txt)
{
    int n = strlen(txt) ;
    if (n == 0) return 0;

    int chr = txt[n - 1];
    if (chr < 65) return 0;
    if (chr > 90 && chr < 97) return 0;
    if (chr > 122) return 0;

    if (n == 1) return 1;

    
    chr = txt[n - 2];
    if (chr == 32) return 1;
    return 0;
}
